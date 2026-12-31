module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Weave
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.RegAnchor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Regularization bound for the passive extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections

variable {R : Arith} [R.Ambient] (A : R.Bundle) {t : ℝ}

open Arith

private theorem reg_lace {B C : Row R.B} (e : B.Iso C) (X : (A.tensor B.bdl).Cut)
    (ht : 0 ≤ t) :
    (A.tensor C.bdl).degree.reg t ((A.gen ◁ₐ e.bdlGen.hom).push X) =
      (A.tensor B.bdl).degree.reg t X := by
  have h := (A.tensor B.bdl).reg_iso (A.tensor C.bdl)
    ((tLeft A.obj).iso e.bdlObj) X ht
  rw [Bundle.mapIso_hom] at h
  change (A.tensor C.bdl).degree.reg t
    (((A.tensor B.bdl).map _ (aid _ ⊗ₐ e.bdlObj.hom)).push X) = _ at h
  rw [Bundle.map_tensor, Bundle.map_aid] at h
  exact h

theorem reg_weave (r : Regs finiteKit.groupoid R)
    {i j : Alphabet} (p : Port i j) (x : (A.tensor (r.tile i)).Cut)
    (ht : 0 ≤ t) :
    (A.tensor (r.tile j)).degree.reg t (r.weave A p x) ≤
      (A.tensor (r.tile i)).degree.reg t x := by
  obtain ⟨k, g, rfl⟩ := p.exists_gate
  rw [Regs.weave_trans, Regs.weave_gate, Regs.weave_left,
    reg_lace _ _ _ ht, reg_lace _ _ _ ht]
  rw [← Bundle.map_tAssoc_hom, ← Bundle.mapIso_hom]
  change (A.tensor ((r.tile i).tensor (r.tile k))).degree.reg _ _ ≤ _
  rw [Bundle.reg_iso _ _ _ _ ht]
  exact reg_tensor _ _ (r.neutral k) (r.rank_tile k) ht

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
