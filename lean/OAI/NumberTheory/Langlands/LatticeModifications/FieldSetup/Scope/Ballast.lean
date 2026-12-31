module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Input
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.BridgeFrame
import OAI.NumberTheory.Langlands.LatticeModifications.RepIntegral

/-! Split basis integrality before making any finite-depth approximations. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticGeometry.Langlands

open Matrix _root_.OAI.NumberTheory.Langlands.Witt Rep
open scoped Laurent.PAdic

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

private lemma lift (x : l.v.val.Comp) (h : ‖x‖ ≤ 1) :
    l.tube x ∈ Set.range (algebraMap (AinfC p) (FrameC p)) := by
  have hy : ‖l.wint x‖ ≤ 1 := (l.isometry_wint.norm_map_of_map_zero (map_zero _) x).trans_le h
  exact ⟨CpUnram.toAinf p ⟨_, hy⟩, CpUnram.frame_toAinf p ⟨_, hy⟩⟩

public lemma ballast (i j) :
    l.Bf.val i j ∈ Set.range (algebraMap (AinfC p) (FrameC p)) ∧
    (l.Bf⁻¹).val i j ∈ Set.range (algebraMap (AinfC p) (FrameC p)) := by
  rw [Bf_tube, ← map_inv]
  exact ⟨lift l _ (S.whole_Bv l.v i j),
    lift l _ (whole_inv (S.whole_Bv l.v) (S.det_Bv l.v l.discF) i j)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
