module

public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic
public import OAI.NumberTheory.ShaFiniteness.FS.BAction
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport
import OAI.NumberTheory.ShaFiniteness.Op.PortCoeff

/-!
# Invertibility and triangularity of the gauge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Stage Obj OAI.NumberTheory.RankCircuits NSA Function

variable {D : Script}

lemma Gauge.OK.bijective {C : Stage} {V : C.Obj} (P : BAction D V)
    {g : Gauge D} (ok : g.OK) : Bijective (P.act (g.G 0)) := by
  apply Hom.bijective_of_comp (g := P.act g.B)
  · exact ((P.act_mul ok.Bgood.rat (ok.Ggood 0).rat).symm.trans
      (congrArg P.act ok.BG)).trans P.act_one
  · exact ((P.act_mul (ok.Ggood 0).rat ok.Bgood.rat).symm.trans
      (congrArg P.act ok.GB)).trans P.act_one

lemma Gauge.triangular (g : Gauge D) (σ : D.Br) {x y : D.S} {t}
    (h : (g.G 0 σ).coeff x y t ≠ 0) :
    hval (g.port y) ≤ hval (g.port x) := by
  unfold G at h
  have a := Op.coeff_ne_of_inflate h
  rw [Gmat, Op.coeff_ofMatrix] at a
  split at a
  · generalize g.port x = i at a ⊢
    generalize g.port y = j at a ⊢
    standardize with a
    by_contra! e
    simp [rows,Nat.choose_eq_zero_of_lt e] at a
  · contradiction

end OAI.NumberTheory.ShaFiniteness
