module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Relay
public import OAI.NumberTheory.Langlands.PackOn.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Scale
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Tandem

/-!
# Promotion using a new amplifier

A more flexible criterion, allowing a prescribed amplifier on the old
positions without requiring move-equivariance.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand

open scoped Ac
open WireSys.Amplifier (adapter)

variable {N L : Ac}
  [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
  [Tensor L] [Abel L] [Measured L] [TensorMeasured L]
  {S T : Store} {B : ChartBook S} {K : PackOn B N} {F : TFun N L}
  (U : Amplified K) [U.w.Sound] {W : Stock L T}
  (A : (WireSys.ofCategory L).Amplifier (K.after F) W.sys)

include U A in
theorem retrofit_scale : F.toAF.Scales 1 :=
  U.scales_of_transport F
    (fun i => (WireSys.mass_ofCategory ..).symm.trans (A.small i)) (forward K F)

theorem retrofit [Reamp.{0}] [HasDenseExtensions.{0}] (hu : W.port.W = 1) :
    ∃ M : Hoist U.w (W.pull F), ∀ i {X Y} (f : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)),
      M.read (M.push.map (U.feed i f)) =
        (A.pre (Packed.unscale L)).tick i
          ((F.mul (K.bat i) X).hom ≫ₐ F.map f ≫ₐ (F.mul (K.bat i) Y).inv) := by
  obtain ⟨M, g⟩ := hoist_feed A U (forward K F) (retrofit_scale U A) hu
  refine ⟨M, fun i X Y f => ?_⟩
  have a (Z) : adapter (forward K F) i Z = F.mul (K.bat i) Z := by
    apply IsoA.ext
    change aid _ ▷ₐ _ ≫ₐ (F.mul ..).hom = _
    rw [tMap_aid, Mor.aid_seq]
    rfl
  rw [g, a, a]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand
