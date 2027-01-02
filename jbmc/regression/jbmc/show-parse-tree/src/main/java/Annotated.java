@Marker
@Values(
  intValue = 42,
  longValue = 1234567890123L,
  floatValue = 1.5f,
  doubleValue = 2.25,
  stringValue = "text",
  enumValue = Colour.GREEN,
  classValue = String.class,
  annotationValue = @Marker,
  stringArray = {"a", "b"},
  intArray = {1, 2},
  classArray = {int.class, Integer[].class})
public class Annotated {
  @Marker
  int field;

  @Values(stringValue = "method")
  static void method(@Marker int parameter) {
  }
}
