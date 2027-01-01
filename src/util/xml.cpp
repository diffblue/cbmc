/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "xml.h"

#include "exception_utils.h"
#include "string2int.h"
#include "structured_data.h"
#include "unicode.h"

#include <ostream>

void xmlt::clear()
{
  data.clear();
  name.clear();
  attributes.clear();
  elements.clear();
}

void xmlt::swap(xmlt &xml)
{
  xml.data.swap(data);
  xml.attributes.swap(attributes);
  xml.elements.swap(elements);
  xml.name.swap(name);
}

void xmlt::output(std::ostream &out, unsigned indent) const
{
  // 'name' needs to be set, or we produce mal-formed
  // XML.

  PRECONDITION(!name.empty());

  do_indent(out, indent);

  out << '<' << name;

  for(const auto &attribute : attributes)
  {
    // it.first needs to be non-empty
    if(attribute.first.empty())
      continue;
    out << ' ' << attribute.first
        << '=' << '"';
    escape_attribute(attribute.second, out);
    out << '"';
  }

  if(elements.empty() && data.empty())
  {
    out << "/>" << "\n";
    return;
  }

  out << '>';

  if(elements.empty())
    escape(data, out);
  else
  {
    out << "\n";

    for(const auto &element : elements)
      element.output(out, indent+2);

    do_indent(out, indent);
  }

  out << '<' << '/' << name << '>' << "\n";
}

/// \return whether XML 1.0 permits the character \p c (production Char,
///   https://www.w3.org/TR/xml/#charsets), given that \p c is neither a
///   surrogate nor beyond U+10FFFF, as \ref decode_utf8 ensures
static bool is_xml_char(char32_t c)
{
  // Char ::= #x9 | #xA | #xD | [#x20-#xD7FF] | [#xE000-#xFFFD] |
  //          [#x10000-#x10FFFF]
  return c == 0x9 || c == 0xA || c == 0xD ||
         (c >= 0x20 && c != 0xFFFE && c != 0xFFFF);
}

/// Write the character of \p s that starts at byte \p pos to \p out as it
/// is, or, if XML 1.0 cannot contain it, as escape sequences of a backslash
/// and three octal digits, one per byte, which is a form of escape sequence
/// that expr2c also writes in string literals. XML 1.0 cannot contain the
/// control characters other than tab, line feed and carriage return, not
/// even as character references, nor U+FFFE and U+FFFF. As XML output
/// declares UTF-8 as its encoding, a byte that does not start a well-formed
/// UTF-8 sequence is written as an escape sequence by itself.
/// \param s: the string to write
/// \param pos: the position in \p s of the byte to write
/// \param out: the stream to write to
/// \return the number of bytes of \p s written, at least one
static std::size_t
write_xml_char(const std::string &s, std::size_t pos, std::ostream &out)
{
  // ASCII other than control characters, without decoding
  const unsigned char lead = static_cast<unsigned char>(s[pos]);
  if(lead >= 0x20 && lead <= 0x7f)
  {
    out << s[pos];
    return 1;
  }

  const auto decoded = decode_utf8(s, pos);
  if(decoded.has_value() && is_xml_char(decoded->first))
  {
    out.write(s.data() + pos, static_cast<std::streamsize>(decoded->second));
    return decoded->second;
  }

  const std::size_t length = decoded.has_value() ? decoded->second : 1;
  for(std::size_t i = pos; i < pos + length; ++i)
  {
    const unsigned char byte = static_cast<unsigned char>(s[i]);
    out << '\\' << static_cast<char>('0' + (byte >> 6))
        << static_cast<char>('0' + ((byte >> 3) & 7))
        << static_cast<char>('0' + (byte & 7));
  }

  return length;
}

/// escaping for XML elements; characters that XML 1.0 cannot contain, and
/// bytes that are not well-formed UTF-8, are written as described for
/// \ref write_xml_char
void xmlt::escape(const std::string &s, std::ostream &out)
{
  for(std::size_t pos = 0; pos < s.size(); ++pos)
  {
    const char ch = s[pos];
    switch(ch)
    {
    case '&':
      out << "&amp;";
      break;

    case '<':
      out << "&lt;";
      break;

    case '>':
      out << "&gt;";
      break;

    case '\r':
      break; // drop!

    case '\n':
      out << '\n';
      break;

    case 0x9:  // TAB
    case 0x7F: // DEL
      out << "&#" << std::to_string((unsigned char)ch) << ';';
      break;

    default:
      pos += write_xml_char(s, pos, out) - 1;
    }
  }
}

/// escaping for XML attributes, assuming that double quotes " are used
/// consistently, not single quotes; characters that XML 1.0 cannot contain,
/// and bytes that are not well-formed UTF-8, are written as described for
/// \ref write_xml_char
void xmlt::escape_attribute(const std::string &s, std::ostream &out)
{
  for(std::size_t pos = 0; pos < s.size(); ++pos)
  {
    const char ch = s[pos];
    switch(ch)
    {
    case '&':
      out << "&amp;";
      break;

    case '<':
      out << "&lt;";
      break;

    case '>':
      out << "&gt;";
      break;

    case '"':
      out << "&quot;";
      break;

    case 0x9:  // TAB
    case 0xA:  // LF
    case 0xD:  // CR
    case 0x7F: // DEL
      out << "&#" << std::to_string((unsigned char)ch) << ';';
      break;

    default:
      pos += write_xml_char(s, pos, out) - 1;
    }
  }
}

bool xmlt::is_printable_xml(const std::string &s)
{
  for(std::size_t pos = 0; pos < s.size();)
  {
    const auto decoded = decode_utf8(s, pos);
    if(!decoded.has_value() || !is_xml_char(decoded->first))
      return false;

    pos += decoded->second;
  }

  return true;
}

void xmlt::do_indent(std::ostream &out, unsigned indent)
{
  out << std::string(indent, ' ');
}

xmlt::elementst::const_iterator xmlt::find(const std::string &key) const
{
  for(elementst::const_iterator it=elements.begin();
      it!=elements.end();
      it++)
    if(it->name == key)
      return it;

  return elements.end();
}

xmlt::elementst::iterator xmlt::find(const std::string &key)
{
  for(elementst::iterator it=elements.begin();
      it!=elements.end();
      it++)
    if(it->name == key)
      return it;

  return elements.end();
}

void xmlt::set_attribute(
  const std::string &attribute,
  unsigned value)
{
  set_attribute(attribute, std::to_string(value));
}

void xmlt::set_attribute(
  const std::string &attribute,
  unsigned long value)
{
  set_attribute(attribute, std::to_string(value));
}

void xmlt::set_attribute(
  const std::string &attribute,
  unsigned long long value)
{
  set_attribute(attribute, std::to_string(value));
}

void xmlt::set_attribute(
  const std::string &attribute,
  const std::string &value)
{
  if((value[0]=='\"' && value[value.size()-1]=='\"') ||
      (value[0]=='\'' && value[value.size()-1]=='\''))
  {
    attributes[attribute]=value.substr(1, value.size()-2);
  }
  else
  {
    attributes[attribute]=value;
  }
}

/// takes a string and unescapes any xml style escaped symbols
/// \par parameters: a string
/// \return the unescaped string
std::string xmlt::unescape(const std::string &str)
{
  std::string result;

  result.reserve(str.size());

  for(std::string::const_iterator it=str.begin();
      it!=str.end();
      it++)
  {
    if(*it=='&')
    {
      std::string tmp;
      it++;

      while(it!=str.end() && *it!=';')
        tmp+=*it++;

      if(tmp=="gt")
        result+='>';
      else if(tmp=="lt")
        result+='<';
      else if(tmp=="amp")
        result+='&';
      else if(tmp[0]=='#' && tmp[1]!='x')
      {
        char c=unsafe_string2int(tmp.substr(1, tmp.size()-1));
        result+=c;
      }
      else
        throw deserialization_exceptiont("unknown XML escape code: " + tmp);
    }
    else
      result+=*it;
  }

  return result;
}
bool operator==(const xmlt &a, const xmlt &b)
{
  return a.name == b.name && a.data == b.data && a.elements == b.elements &&
         a.attributes == b.attributes;
}
bool operator!=(const xmlt &a, const xmlt &b)
{
  return !(a == b);
}

xmlt xml_node(const std::pair<labelt, structured_data_entryt> &entry)
{
  const labelt &label = entry.first;
  const structured_data_entryt &data = entry.second;
  xmlt output_data{label.kebab_case()};
  if(data.is_leaf())
  {
    output_data.data = data.leaf_data();
  }
  else
  {
    const auto &children = data.children();
    output_data.elements =
      make_range(children).map(xml_node).collect<std::list<xmlt>>();
  }
  return output_data;
}

xmlt to_xml(const structured_datat &data)
{
  if(data.data().size() == 0)
    return xmlt{};
  if(data.data().size() == 1)
  {
    return xml_node(*data.data().begin());
  }
  else
  {
    xmlt root{"root"};
    root.elements =
      make_range(data.data()).map(xml_node).collect<std::list<xmlt>>();
    return root;
  }
}
