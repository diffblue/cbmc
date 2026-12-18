// wget's src/css-url.c declares flex's int yylex_destroy(void) as
// extern void yylex_destroy(void);
extern void destroy(void);

void use_void(void)
{
  destroy();
}
