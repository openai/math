module

public import OAI.Yamabe.TorusCap.DiskBundle.AlgebraData
import OAI.Yamabe.Surgery.Drilling.TaperCigarProfile

namespace OAI

namespace Yamabe.TorusCap.DiskBundleGeometry

open Surgery.Drilling.CigarProfile

public theorem profileIdentities : DiskBundle.ProfileBounds :=
  ⟨lenMer_pos, lenU_pos, lenV_pos, profile_spec, deriv_small, deriv_large, gauss_small,
    gauss_large, gauss_nonneg, gauss_pos, continuous_gauss, deriv2_profile⟩

end Yamabe.TorusCap.DiskBundleGeometry

end OAI
