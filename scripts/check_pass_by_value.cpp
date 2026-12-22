// Detect parameters of cheap-to-copy types passed by const reference.
//
// Implements C++ Core Guidelines F.16 ("for `in` parameters, pass cheaply
// copied types by value and others by reference to const"). The set of
// "cheap" types is configured below in CHEAP_TYPES; it currently lists
// dstringt (= irep_idt), which holds a single unsigned table index. dstringt
// is trivially copyable (see the static_asserts in unit/util/dstring.cpp), so
// that, under the Itanium C++ ABI, a dstringt argument is passed in a
// register, whereas a `const dstringt &` argument is the address of an object
// in memory, which the callee must load from.
//
// The matcher is `parmVarDecl()`. Function and method parameters are
// flagged, and --fix rewrites them in place. Named parameters of function
// types, e.g. `k` in `std::function<void(const irep_idt &k)>`, are flagged
// but not rewritten: they are not parameters of a function declaration that
// the rewrite could keep consistent with the other declarations of that
// function. Parameters whose type is spelled in a macro expansion are
// flagged, but not rewritten either. Parameters whose type is spelled as a
// template parameter (e.g. `const K &` in a class template instantiated with
// K = irep_idt), and those of copy and move constructors and assignment
// operators, are not flagged.
//
// Limitation: anonymous parameters in non-instantiated typedefs of
// std::function (e.g. `using cb = std::function<void(const irep_idt &)>`)
// don't produce a ParmVarDecl in Clang's AST and therefore are not
// caught here. A complementary `FunctionProtoTypeLoc` walker would
// close this gap; for now, regressions of that specific shape need
// to be caught by code review or a follow-up grep sweep. Code that the
// preprocessor removes (e.g., `#if 0` or a branch of `#ifdef`) is not
// seen either.
//
// Build (with LLVM_CONFIG naming the llvm-config of an installed LLVM):
//   clang++ -o check-pass-by-value scripts/check_pass_by_value.cpp \
//     $($LLVM_CONFIG --cxxflags | sed 's/-Werror//g') \
//     -L$($LLVM_CONFIG --libdir) -lclang-cpp \
//     $($LLVM_CONFIG --ldflags --libs --system-libs) -fno-rtti
// scripts/run_pass_by_value_check.sh does this.
//
// Usage (check):
//   ./check-pass-by-value -p build/compile_commands.json src/foo/*.cpp
// Usage (rewrite in-place):
//   ./check-pass-by-value --fix -p build/compile_commands.json src/foo/*.cpp
//
// The exit status is non-zero if a translation unit could not be parsed or,
// with --fix, if a rewrite could not be saved.

#include <map>
#include <set>
#include <string>

#include "clang/ASTMatchers/ASTMatchFinder.h"
#include "clang/ASTMatchers/ASTMatchers.h"
#include "clang/Frontend/FrontendActions.h"
#include "clang/Lex/Lexer.h"
#include "clang/Tooling/CommonOptionsParser.h"
#include "clang/Tooling/Refactoring.h"
#include "clang/Tooling/Tooling.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/raw_ostream.h"

using namespace clang;
using namespace clang::ast_matchers;
using namespace clang::tooling;

static llvm::cl::OptionCategory Cat("check-pass-by-value");
static llvm::cl::opt<bool> Fix(
  "fix",
  llvm::cl::desc("Rewrite each finding in place: replace 'const T &' "
                 "with 'T'"),
  llvm::cl::cat(Cat));
static llvm::cl::opt<std::string> PathFilter(
  "path-filter",
  llvm::cl::desc("Only act on findings whose absolute path contains this "
                 "substring (matches anywhere). Default: act everywhere."),
  llvm::cl::cat(Cat));

/// Types that are "cheap to copy" per C++ Core Guidelines F.16, matched by
/// the fully-qualified name of their record
/// (CXXRecordDecl::getQualifiedNameAsString()). Using the qualified name
/// avoids over-matching unrelated types that merely share a simple name. To
/// extend, add the fully-qualified name of a class. This name does not
/// include template arguments: for a specialisation of a class template, it
/// is the name of the template (e.g., `std::_List_const_iterator` for
/// `std::list<T>::const_iterator` with libstdc++), so that adding it would
/// match all specialisations of that template.
static const std::set<std::string> CHEAP_TYPES = {
  // dstringt holds a single unsigned table index. irep_idt is a typedef
  // for dstringt; it lives in the global namespace, so its qualified name
  // is just "dstringt".
  "dstringt",
};

/// Return true if QT is one of the configured cheap-to-copy types.
static bool isCheapType(QualType QT)
{
  if(QT.isNull())
    return false;
  // Strip references and cv-qualifiers; we want the underlying record.
  if(QT->isReferenceType())
    QT = QT.getNonReferenceType();
  QT = QT.getLocalUnqualifiedType();
  // Resolve typedefs to the canonical record (e.g., irep_idt -> dstringt).
  const CXXRecordDecl *RD = QT->getAsCXXRecordDecl();
  if(!RD)
    return false;
  return CHEAP_TYPES.count(RD->getQualifiedNameAsString()) > 0;
}

/// Reconstruct a short signature snippet for the parameter, of the form
/// "const T &name", using the source spelling where possible (so users
/// see "const irep_idt &" rather than "const dstringt &"). For a parameter
/// declared in a macro expansion, this is the text of the expansion's
/// invocation.
static std::string spellingFor(
  const ParmVarDecl *PVD,
  const SourceManager &SM,
  const LangOptions &LO)
{
  SourceRange R = PVD->getSourceRange();
  StringRef Text;
  if(R.isValid())
    Text = Lexer::getSourceText(SM.getExpansionRange(R), SM, LO);
  if(Text.empty())
    return PVD->getType().getAsString() + " " + PVD->getNameAsString();
  // Collapse consecutive whitespace for readability of multi-line decls.
  std::string Out;
  Out.reserve(Text.size());
  bool PrevSpace = false;
  for(char c : Text)
  {
    if(c == '\n' || c == '\r' || c == '\t' || c == ' ')
    {
      if(!PrevSpace)
        Out.push_back(' ');
      PrevSpace = true;
    }
    else
    {
      Out.push_back(c);
      PrevSpace = false;
    }
  }
  return Out;
}

/// Find the location of the `const` keyword among the raw tokens in the
/// file range [Begin, End). Returns an invalid location if there is none or
/// more than one.
static SourceLocation findConst(
  SourceLocation Begin,
  SourceLocation End,
  const SourceManager &SM,
  const LangOptions &LO)
{
  SourceLocation Found;
  unsigned Count = 0;
  SourceLocation Loc = Begin;
  while(Loc.isValid() && SM.isBeforeInTranslationUnit(Loc, End))
  {
    Token Tok;
    if(Lexer::getRawToken(Loc, Tok, SM, LO, /*IgnoreWhiteSpace=*/true))
      return SourceLocation();
    if(!SM.isBeforeInTranslationUnit(Tok.getLocation(), End))
      break;
    if(Tok.is(tok::raw_identifier) && Tok.getRawIdentifier() == "const")
    {
      Found = Tok.getLocation();
      ++Count;
    }
    Loc = Tok.getEndLoc();
  }
  return Count == 1 ? Found : SourceLocation();
}

static bool isIdentifierChar(char c)
{
  return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
         (c >= '0' && c <= '9') || c == '_';
}

/// Compute the replacement that removes the token of length \p Length at
/// \p Loc together with adjacent whitespace: the whitespace that follows it,
/// or, at the end of a line or before a closing parenthesis, comma or angle
/// bracket, the whitespace that precedes it. If this would join two
/// identifiers, replace the token by a single space instead.
static Replacement
removeToken(SourceLocation Loc, unsigned Length, const SourceManager &SM)
{
  const char *Start = SM.getCharacterData(Loc);
  const char *A = Start;
  const char *B = Start + Length;
  while(*B == ' ' || *B == '\t')
    ++B;
  if(*B == '\n' || *B == '\r' || *B == ')' || *B == ',' || *B == '>')
  {
    B = Start + Length;
    while(A[-1] == ' ' || A[-1] == '\t')
      --A;
  }
  const std::string Text =
    isIdentifierChar(A[-1]) && isIdentifierChar(*B) ? " " : "";
  return Replacement(
    SM,
    CharSourceRange::getCharRange(
      Loc.getLocWithOffset(A - Start), Loc.getLocWithOffset(B - Start)),
    Text);
}

class ParamCallback : public MatchFinder::MatchCallback
{
public:
  std::map<std::string, Replacements> *Replace = nullptr;
  /// Number of replacements that could not be queued.
  unsigned FailedReplacements = 0;

  void run(const MatchFinder::MatchResult &Result) override
  {
    const auto *PVD = Result.Nodes.getNodeAs<ParmVarDecl>("param");
    if(!PVD)
      return;

    const auto &SM = *Result.SourceManager;
    SourceLocation Loc = PVD->getLocation();
    if(Loc.isInvalid())
      return;

    // Skip parameters declared in system headers (e.g., libstdc++
    // template specialisations of std::less<irep_idt>): these are not
    // ours to fix and would create thousands of spurious findings.
    if(SM.isInSystemHeader(Loc))
      return;

    // We do *not* restrict to "main" files: most parameter declarations
    // live in headers (class definitions, function declarations), so we
    // need to follow #includes. Duplicates that arise from the same
    // header being parsed by many TUs are removed below via the Seen
    // set, keyed by (file, line, column).

    // The parameter type must be a const lvalue reference to one of our
    // cheap-to-copy types.
    QualType PT = PVD->getType();
    if(!PT->isLValueReferenceType())
      return;
    QualType Pointee = PT->getPointeeType();
    if(!Pointee.isConstQualified())
      return;
    if(!isCheapType(Pointee))
      return;

    // Skip parameters of special member functions whose signature is
    // dictated by the language: copy/move constructors and copy/move
    // assignment operators must take `const T &` (or `T &&`) and
    // returning by value would not compile.
    const auto *FD = dyn_cast<FunctionDecl>(PVD->getDeclContext());

    // Whether the parameter is one we are willing to rewrite in place.
    // Parameter names that appear inside function-type template
    // arguments (e.g. `std::function<void(const irep_idt &k)>`) have
    // their enclosing FunctionDecl in DeclContext but are NOT in that
    // FunctionDecl's getParamDecl() list. Rewriting them in isolation
    // desynchronises an in-class declaration from its out-of-class
    // definition, so we still flag them (so CI can catch any new
    // ones), but we don't auto-rewrite them.
    bool isFixable = false;
    if(FD)
    {
      for(unsigned i = 0; i < FD->getNumParams(); ++i)
      {
        if(FD->getParamDecl(i) == PVD)
        {
          isFixable = true;
          break;
        }
      }
    }

    if(FD)
    {
      // Declarations that the user did not write, such as the constructors
      // that `using base::base;` inherits, follow the declaration they are
      // derived from, which is checked itself.
      if(FD->isImplicit())
        return;
      if(const auto *CtorD = dyn_cast<CXXConstructorDecl>(FD))
      {
        if(CtorD->isInheritingConstructor())
          return;
        if(CtorD->isCopyConstructor() || CtorD->isMoveConstructor())
          return;
      }
      if(const auto *MD = dyn_cast<CXXMethodDecl>(FD))
      {
        if(MD->isCopyAssignmentOperator() || MD->isMoveAssignmentOperator())
          return;
      }
      // Skip parameters of function template *instantiations*. We still
      // see the original template's parameters separately (and flag
      // those when the type is spelled as e.g. `const irep_idt &`); the
      // instantiations only pop up because Clang substituted a template
      // parameter to one of our cheap types, which is not something the
      // user can fix locally without changing the template signature
      // (and thereby pessimising other instantiations).
      if(FD->isTemplateInstantiation())
        return;
      // Same reasoning for member functions of implicit instantiations of
      // class templates: the source-as-written signature may use a
      // template type parameter (e.g. `const keyT &`) that happens to
      // have been substituted to one of our cheap types. Explicit
      // specialisations (e.g. `template <> struct std::hash<dstringt>`)
      // are written by the user and are checked.
      if(const auto *MD = dyn_cast<CXXMethodDecl>(FD))
      {
        if(
          const auto *CTSD =
            dyn_cast<ClassTemplateSpecializationDecl>(MD->getParent()))
        {
          if(CTSD->getSpecializationKind() != TSK_ExplicitSpecialization)
            return;
        }
      }
    }

    // Skip if the parameter's source-as-written type is a (substituted)
    // template type parameter or otherwise dependent. Only flag when
    // the user actually wrote one of our cheap types, e.g.
    // `const irep_idt &x` or `const dstringt &x`. We walk the type
    // sugar chain rather than only inspecting the top-level type, so
    // that constructs like `const value_type &` -- where `value_type`
    // is a typedef whose substituted form is `dstringt` only because
    // the enclosing class template was instantiated with a cheap key
    // type -- are recognised and skipped.
    if(const TypeSourceInfo *TSI = PVD->getTypeSourceInfo())
    {
      QualType AsWritten = TSI->getType().getNonReferenceType();
      ASTContext &Ctx = *Result.Context;
      QualType Cur = AsWritten;
      while(!Cur.isNull())
      {
        const Type *T = Cur.getTypePtr();
        if(
          isa<SubstTemplateTypeParmType>(T) || isa<TemplateTypeParmType>(T) ||
          isa<SubstTemplateTypeParmPackType>(T) || isa<DependentNameType>(T))
          return;
        QualType Next = Cur.getSingleStepDesugaredType(Ctx);
        if(Next == Cur)
          break;
        Cur = Next;
      }
    }

    PresumedLoc PL = SM.getPresumedLoc(Loc);
    if(PL.isInvalid())
      return;

    // If --path-filter is set, drop findings whose file path doesn't
    // contain that substring (after path normalisation).
    if(!PathFilter.empty())
    {
      StringRef FN = PL.getFilename();
      if(FN.find(PathFilter) == StringRef::npos)
        return;
    }

    // Deduplicate: a single parameter declaration in source can match
    // multiple times via template instantiations. Keying by absolute
    // (file, line, column) collapses these to a single warning.
    Key K{PL.getFilename(), PL.getLine(), PL.getColumn()};
    if(!Seen.insert(K).second)
      return;

    const LangOptions &LO = Result.Context->getLangOpts();
    std::string Spelling = spellingFor(PVD, SM, LO);

    // Build the entire diagnostic line in a string and emit it with a
    // single write, so that concurrent parallel runs do not interleave
    // partial lines on stdout.
    std::string Line;
    {
      llvm::raw_string_ostream OS(Line);
      OS << PL.getFilename() << ":" << PL.getLine() << ":" << PL.getColumn()
         << ": warning: parameter '" << PVD->getNameAsString() << "' has type '"
         << PT.getAsString()
         << "' which is cheap to copy; pass by value "
            "[cprover-pass-cheap-by-value]: "
         << Spelling << "\n";
    }
    llvm::outs() << Line;
    llvm::outs().flush();

    // In --fix mode, also queue in-place replacements that rewrite the
    // parameter's type from `const T &` to `T`: remove the `const` keyword
    // and the `&`, each with the whitespace that follows it. Anything else
    // in the declaration, such as comments or attributes, is kept, and so
    // is the user's choice of spelling (`irep_idt` vs. `dstringt`).
    if(Replace == nullptr)
      return;
    // Only auto-rewrite parameters that are real method/function
    // parameters; see the isFixable comment above.
    if(!isFixable)
      return;
    const TypeSourceInfo *TSI = PVD->getTypeSourceInfo();
    if(!TSI)
      return;
    auto RefTL = TSI->getTypeLoc().getAs<LValueReferenceTypeLoc>();
    if(!RefTL)
      return;
    TypeLoc Inner = RefTL.getPointeeLoc();
    // Do not rewrite anything that is spelled in a macro expansion: the
    // replacement would apply to the macro's arguments or definition.
    SourceLocation Begin = PVD->getBeginLoc();
    SourceLocation Sigil = RefTL.getSigilLoc();
    if(
      Begin.isInvalid() || Sigil.isInvalid() || Begin.isMacroID() ||
      Sigil.isMacroID() || Inner.getBeginLoc().isMacroID() ||
      Inner.getEndLoc().isMacroID() || PVD->getLocation().isMacroID())
    {
      return;
    }
    if(SM.getFileID(Begin) != SM.getFileID(Sigil))
      return;
    // West const (`const irep_idt &`) precedes the type, east const
    // (`irep_idt const &`) follows it.
    SourceLocation ConstLoc = findConst(Begin, Sigil, SM, LO);
    if(ConstLoc.isInvalid())
    {
      llvm::errs() << "warning: not rewriting " << PL.getFilename() << ":"
                   << PL.getLine() << ":" << PL.getColumn()
                   << ": could not find the 'const' keyword\n";
      ++FailedReplacements;
      return;
    }
    for(const Replacement &R :
        {removeToken(ConstLoc, 5, SM), removeToken(Sigil, 1, SM)})
    {
      std::string FilePath = std::string(R.getFilePath());
      if(FilePath.empty())
      {
        ++FailedReplacements;
        continue;
      }
      if(auto Err = (*Replace)[FilePath].add(R))
      {
        llvm::errs() << "warning: failed to add replacement for " << FilePath
                     << ": " << llvm::toString(std::move(Err)) << "\n";
        ++FailedReplacements;
      }
    }
  }

private:
  struct Key
  {
    std::string File;
    unsigned Line;
    unsigned Column;
    bool operator<(const Key &O) const
    {
      if(File != O.File)
        return File < O.File;
      if(Line != O.Line)
        return Line < O.Line;
      return Column < O.Column;
    }
  };
  std::set<Key> Seen;
};

/// Apply \p Reps to the file \p FilePath.
/// \return true if this succeeded
static bool
saveReplacements(const std::string &FilePath, const Replacements &Reps)
{
  auto Buffer = llvm::MemoryBuffer::getFile(FilePath);
  if(!Buffer)
  {
    llvm::errs() << "error: could not read " << FilePath << ": "
                 << Buffer.getError().message() << "\n";
    return false;
  }
  llvm::Expected<std::string> NewContent =
    applyAllReplacements((*Buffer)->getBuffer(), Reps);
  if(!NewContent)
  {
    llvm::errs() << "error: failed to apply replacements for " << FilePath
                 << ": " << llvm::toString(NewContent.takeError()) << "\n";
    return false;
  }
  std::error_code EC;
  llvm::raw_fd_ostream Out(FilePath, EC);
  if(EC)
  {
    llvm::errs() << "error: could not write " << FilePath << ": "
                 << EC.message() << "\n";
    return false;
  }
  Out << *NewContent;
  Out.close();
  if(Out.has_error())
  {
    llvm::errs() << "error: could not write " << FilePath << ": "
                 << Out.error().message() << "\n";
    Out.clear_error();
    return false;
  }
  return true;
}

int main(int argc, const char **argv)
{
  auto EP = CommonOptionsParser::create(argc, argv, Cat);
  if(!EP)
  {
    llvm::errs() << EP.takeError();
    return 1;
  }

  ParamCallback CB;
  MatchFinder Finder;
  Finder.addMatcher(parmVarDecl().bind("param"), &CB);

  if(Fix)
  {
    RefactoringTool Tool(EP->getCompilations(), EP->getSourcePathList());
    Tool.appendArgumentsAdjuster(getInsertArgumentAdjuster(
      "-Wno-unknown-warning-option", ArgumentInsertPosition::BEGIN));
    CB.Replace = &Tool.getReplacements();
    int RC = Tool.run(newFrontendActionFactory(&Finder).get());
    // Manually apply replacements rather than using runAndSave: the
    // latter returns early when any TU has a parse error (e.g.,
    // optional solver back-ends with missing third-party headers),
    // and we still want fixes for the TUs that parsed cleanly. The exit
    // status still reports such parse errors.
    unsigned Saved = 0;
    unsigned Failed = CB.FailedReplacements;
    for(auto &Entry : Tool.getReplacements())
    {
      if(saveReplacements(Entry.first, Entry.second))
        ++Saved;
      else
        ++Failed;
    }
    llvm::errs() << "Saved " << Saved << " files.\n";
    if(Failed != 0)
    {
      llvm::errs() << "error: " << Failed << " rewrites were not saved\n";
      return 1;
    }
    return RC;
  }
  else
  {
    ClangTool Tool(EP->getCompilations(), EP->getSourcePathList());
    Tool.appendArgumentsAdjuster(getInsertArgumentAdjuster(
      "-Wno-unknown-warning-option", ArgumentInsertPosition::BEGIN));
    return Tool.run(newFrontendActionFactory(&Finder).get());
  }
}
