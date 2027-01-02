import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;

@Retention(RetentionPolicy.RUNTIME)
public @interface Values {
  int intValue() default 0;

  long longValue() default 0;

  float floatValue() default 0;

  double doubleValue() default 0;

  String stringValue() default "";

  Colour enumValue() default Colour.RED;

  Class<?> classValue() default Object.class;

  Marker annotationValue() default @Marker;

  String[] stringArray() default {};

  int[] intArray() default {};

  Class<?>[] classArray() default {};
}
