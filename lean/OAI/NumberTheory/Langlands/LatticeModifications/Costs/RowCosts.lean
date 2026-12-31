module

public import OAI.NumberTheory.Langlands.LatticeModifications.Costs
public import OAI.NumberTheory.Langlands.AG.Rows

/-! # Full cost coordinates and domination by supports -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Costs
open AG Lab Collapse

variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {t : Parameter G}
  (C : Costs t)

lemma supp_add (ht : t.Regular) (d e : C.E) :
    C.supp (d+e) = C.supp d ∪ C.supp e := by
  unfold supp
  rw [map_add]
  exact (C.eff d).supp_add (C.eff e) ht

lemma supp_zero (ht : t.Regular) : C.supp 0 = ∅ := by
  rw [supp,map_zero,VDivR.supp_zero ht]

lemma supp_scalar (ht : t.Regular) : C.supp C.scalar = t.sec.zeroSet := by
  rw [supp,eCost_scalar,VDivR.supp_scalar ht]

lemma dom (ht : t.Regular) (R : t.Rows) (d e : C.E) :
    Dom d e ↔ C.supp d ⊆ C.supp e :=
  (C.dom_iff d e).trans (R.dom ht (C.eff d) (C.eff e)).symm

lemma full_of_rows (ht : t.Good) (R : t.Rows) : (standard t).Full := by
  classical
  obtain ⟨s,b,hb,val,k⟩ := R.basis ht
  let L : (s → ℝ) →ₗ[ℝ] VDivR t := {
    toFun := fun x => ∑ i, x i • b i
    map_add' := by simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by simp [mul_smul,Finset.smul_sum]
  }
  have valL (i : s) (x) : R.val i (L x) = x i := by
    change R.val i (∑ j : s, _) = _
    simp [map_sum,val]
  have onto (D) : L (fun i => R.val i D) = D := k D
  have rat (x) : RealCoeff.Rational (L (qr x)) := by
    apply RealCoeff.rationalSubmodule.sum_mem
    intro i _
    rw [qr_apply,Rat.cast_smul_eq_qsmul]
    exact (hb i).smul _
  let C : Costs t := {
    ν := ↥s
    cost := L
    top := fun _ => 1
    cost_top := by
      convert onto (VDivR.scalar t) using 2
      ext; simp
    rational := rat
    bound := fun x => R.bounded (rat x)
  }
  apply full_standard
  refine ⟨C,⟨?_,?_⟩⟩
  · change Function.Bijective L
    exact ⟨fun x y e => funext fun i => by rw [← valL i x,← valL i y,e],
      fun D => ⟨_,onto D⟩⟩
  · intro D h
    choose x hx using fun i : s => R.rational_val i h
    exact ⟨x,(congrArg L (funext hx)).trans (onto D)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Costs
