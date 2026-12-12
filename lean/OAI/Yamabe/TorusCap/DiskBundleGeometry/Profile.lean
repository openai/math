module

public import OAI.Yamabe.TorusCap.DiskBundle.AlgebraData
import OAI.Yamabe.Surgery.Drilling.TaperCigarProfile

/-!
Regularity and endpoint values of the radial profile of the cigar.
-/

namespace OAI

namespace Yamabe.TorusCap.DiskBundleGeometry

open Surgery.Drilling.CigarProfile

public theorem profileIdentities : DiskBundle.ProfileBounds :=
  ⟨speed_pos, speed_smooth, speed_eq_one_near_zero, speed_eq_one_on_collar, profile_spec,
    slope_smooth, slope_eq_two_pi_near_zero, slope_eq_zero_on_collar,
    gauss_small, gauss_large, gauss_nonneg, gauss_pos, continuous_gauss,
    deriv_profile, deriv_slope⟩

end Yamabe.TorusCap.DiskBundleGeometry

end OAI
