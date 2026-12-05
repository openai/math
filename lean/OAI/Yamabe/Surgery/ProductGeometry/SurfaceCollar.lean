module

public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceRegularity

/-! Coframe identities for cylinder and geodesic collar profiles. -/

namespace OAI

public section

namespace Yamabe.Surgery.ProductGeometry

namespace Cyl
export SurfaceCoframes (
  area_apply
  dr_dp
  dr_dt
  vsm_dp
  vsm_dt
)
end Cyl

export SurfaceCoframes (
  profile_congr
  profile_flat
  profile_rep
  profile_g
  profile_area
  profile_l_bound
  profile_symm
  profile_turn
  profile_shows
  profile_regular
  hyper_ok
  hyperU_neg
  hyperV_neg
  hyperU_zero
  hyperV_zero
  cusp_dp
  profile_hyper
  hyper_flat
  hyper_rep
  hyper_g
  hyper_area
  hyper_symm
  hyper_turn
  hyper_shows
  hyper_regular
  pinchedCollar_ok
  pinchedCollar_cusp
  pinchedCollar_flat
  pinchedCollar_rep
  pinchedCollar_q
  pinchedCollar_g
  pinchedCollar_area
  pinchedCollar_symm
  pinchedCollar_turn
  pinchedCollar_shows
  pinchedCollar_regular
  pinchedCollar_bounds
  converted_ok
  converted_hyper
  converted_pinchedCollar
  converted_static
  converted_cusp
  converted_bounds
)

namespace Converted
export SurfaceCoframes (
  U_hyper
  U_pinchedCollar
  U_static
  U_cusp
  U_neg
  smoothAt_U
  V_hyper
  V_pinchedCollar
  V_static
  V_cusp
  V_neg
  smoothAt_V
)
end Converted

end Yamabe.Surgery.ProductGeometry

end

end OAI
