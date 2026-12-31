module

public import OAI.NumberTheory.Langlands.PlaceTower.Lens
import OAI.ArithmeticGeometry.Langlands.CpUnram.TauNR

/-!
# Unramified lifts in a place tower
-/

namespace OAI.NumberTheory.Langlands.PlaceTower

open ArithmeticGeometry.Langlands.CpUnram

public theorem lensAPI : LensAPI where
  exists_lens P E _ v h :=
    ⟨⟨tauNR v (P.cast E v) (P.norm_cast E v) h, isometry_tauNR _ _ (P.norm_cast E v) h,
      theta_tauNR _ _ (P.norm_cast E v) h, frob_tauNR _ _ (P.norm_cast E v) h⟩⟩

end OAI.NumberTheory.Langlands.PlaceTower
