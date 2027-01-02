// GCC's <arm_neon.h> checks the lane of intrinsics such as vgetq_lane_s32 by
// __AARCH64_LANE_CHECK(__vec, __idx), which expands to this call.
typedef __Int32x4_t int32x4_t;

int main()
{
  int32x4_t v = {1, 2, 3, 4};
  __builtin_aarch64_im_lane_boundsi(sizeof(v), sizeof(v[0]), 3);
  __builtin_aarch64_im_lane_boundsi(sizeof(v), sizeof(v[0]), 4);
  __builtin_aarch64_im_lane_boundsi(sizeof(v), sizeof(v[0]), -1);

  int lane;
  if(lane >= 0 && lane < 4)
    __builtin_aarch64_im_lane_boundsi(sizeof(v), sizeof(v[0]), lane);

  return 0;
}
