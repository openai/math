module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Due
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI

/-!
# Sorting lift dues with overshoot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith

variable {R : Arith}

private lemma rk_swap {A B : R.C} [IsTorsion A] [IsTorsion B] (f : Mor A B)
    (U : Sb A) (V : Sb B) :
    rk (f.push U ⊔ V) + rk (U ⊓ f.pull V) = rk U + rk V :=
  R.deg_exchange f U V

private lemma rdist_swap {A B : R.C} [IsTorsion A] [IsTorsion B] (f : Mor A B)
    (U X : Sb A) (V Y : Sb B) :
    rdist (f.push U ⊔ V) (f.push X ⊔ Y) +
      rdist (U ⊓ f.pull V) (X ⊓ f.pull Y) ≤ rdist U X + rdist V Y := by
  have g : f.push (U ⊓ X) ⊔ (V ⊓ Y) ≤ (f.push U ⊔ V) ⊓ (f.push X ⊔ Y) :=
    le_inf (sup_le_sup (f.push_mono inf_le_left) inf_le_left)
      (sup_le_sup (f.push_mono inf_le_right) inf_le_right)
  have h : (U ⊓ X) ⊓ f.pull (V ⊓ Y) ≤ (U ⊓ f.pull V) ⊓ (X ⊓ f.pull Y) :=
    le_inf (inf_le_inf inf_le_left (f.pull_mono inf_le_left))
      (inf_le_inf inf_le_right (f.pull_mono inf_le_right))
  have e {C : R.C} [IsTorsion C] (x y : Sb C) :
      rdist x y = rk x + rk y - 2 * rk (x ⊓ y) := by
    unfold rdist gap
    rw [inf_comm x y]; ring
  simp only [e]
  linarith [rk_swap f U V, rk_swap f X Y, rk_swap f (U ⊓ X) (V ⊓ Y),
    rk_mono g, rk_mono h]


namespace Period

variable [Excess R] {v : R.Place} {T : ℝ} [v.canSpec.Good] {A B : R.Bundle}
variable (p : Period v T)
include p

lemma excess_le (f : Mor A.obj B.obj) {X : A.Cut} {Y : B.Cut}
    (hx : A.Rational X) (hy : B.Rational Y) :
    v.canSpec.excessMap (-T) 0 A B f X Y ≤
      (B.d ((A.map B f).push X ⊔ Y)).toReal + (A.d (X ⊓ (A.map B f).pull Y)).toReal -
        (A.d X).toReal - (B.d Y).toReal := by
  have h : Pairwise (fun _ _ : Unit => v.Coprime v) :=
    fun _ _ h => (h (Subsingleton.elim ..)).elim
  simpa only [Finset.sum_singleton, p.one, one_mul] using
    sum_weight_mul_excessMap_le (v := fun _ => v) h (fun _ => v.canSpec)
      {()} (fun _ => -T) (fun _ => 0) f hx hy

omit [Excess R] in
private lemma sup_fee (f : Mor A.obj B.obj) (X : A.Cut) (Y : B.Cut) :
    rdist (((v.reduce (-T) 0).map f).push (sp v T A X) ⊔ sp v T B Y)
      (sp v T B ((A.map B f).push X ⊔ Y)) = v.canSpec.excessMap (-T) 0 A B f X Y := by
  rw [rdist_of_le, v.canSpec.excessMap_eq, p.width, p.len, p.rk_sp]
  · rfl
  exact sup_le (v.canSpec.push_sp_le _ _ A B f le_sup_left)
    (v.canSpec.sp_mono _ _ _ le_sup_right)

omit [Excess R] in
private lemma inf_fee (f : Mor A.obj B.obj) (X : A.Cut) (Y : B.Cut) :
    rdist (sp v T A X ⊓ ((v.reduce (-T) 0).map f).pull (sp v T B Y))
      (sp v T A (X ⊓ (A.map B f).pull Y)) = v.canSpec.excessMap (-T) 0 A B f X Y := by
  rw [rdist_comm, rdist_of_le, Specialization.excessMap, p.width, p.len, p.rk_sp]
  · rfl
  refine le_inf (v.canSpec.sp_mono _ _ _ inf_le_left) ?_
  rw [← Mor.push_le_iff]
  exact v.canSpec.push_sp_le _ _ A B f (Mor.push_le_iff.mpr inf_le_right)


lemma due_swap (f : Mor A.obj B.obj) (U : wCut v T A) (V : wCut v T B)
    {X : A.Cut} {Y : B.Cut} (hx : A.Rational X) (hy : B.Rational Y) :
    due v T B (((v.reduce (-T) 0).map f).push U ⊔ V) ((A.map B f).push X ⊔ Y) +
      due v T A (U ⊓ ((v.reduce (-T) 0).map f).pull V) (X ⊓ (A.map B f).pull Y) ≤
        due v T A U X + due v T B V Y := by
  simp only [p.due_eq]
  refine (add_le_add (sub_le_sub_right
    (rdist_triangle _ (((v.reduce (-T) 0).map f).push (sp v T A X) ⊔ sp v T B Y) _) _)
    (sub_le_sub_right
      (rdist_triangle _ (sp v T A X ⊓ ((v.reduce (-T) 0).map f).pull (sp v T B Y)) _) _)).trans ?_
  rw [p.sup_fee, p.inf_fee]
  linarith [p.excess_le f hx hy,
    rdist_swap ((v.reduce (-T) 0).map f) U (sp v T A X) V (sp v T B Y)]


lemma dueMin_swap (n : A.Neutral) (m : B.Neutral) (f : Mor A.obj B.obj)
    (U : wCut v T A) (V : wCut v T B) :
    dueMin v T B (((v.reduce (-T) 0).map f).push U ⊔ V) +
      dueMin v T A (U ⊓ ((v.reduce (-T) 0).map f).pull V) ≤
        dueMin v T A U + dueMin v T B V := by
  refine sub_le_iff_le_add.mp (le_dueMin _ fun X hx => sub_le_comm.mpr
    (le_dueMin _ fun Y hy => sub_le_iff_le_add'.mpr ?_))
  exact (add_le_add (p.dueMin_le m _ ((hx.push B f).sup hy))
    (p.dueMin_le n _ (hx.inf (hy.pull A f)))).trans (p.due_swap f U V hx hy)

lemma dueMin_sort (n : A.Neutral) (U V : wCut v T A) :
    dueMin v T A (U ⊔ V) + dueMin v T A (U ⊓ V) ≤
      dueMin v T A U + dueMin v T A V := by
  simpa using p.dueMin_swap n n (aid _) U V

lemma dueMin_push (n : A.Neutral) (m : B.Neutral) (f : Mor A.obj B.obj)
    (U : wCut v T A) :
    dueMin v T B (((v.reduce (-T) 0).map f).push U) ≤ dueMin v T A U := by
  have h := p.dueMin_swap n m f U ⊥
  rw [sup_bot_eq, p.dueMin_bot m, add_zero] at h
  exact (le_add_of_nonneg_right (p.dueMin_nonneg n _)).trans h


lemma dueMin_sup (n : A.Neutral) (U V : wCut v T A) :
    dueMin v T A (U ⊔ V) ≤ dueMin v T A U + dueMin v T A V :=
  (le_add_of_nonneg_right (p.dueMin_nonneg n _)).trans (p.dueMin_sort n U V)

lemma dueMin_inf (n : A.Neutral) (U V : wCut v T A) :
    dueMin v T A (U ⊓ V) ≤ dueMin v T A U + dueMin v T A V :=
  (le_add_of_nonneg_left (p.dueMin_nonneg n _)).trans (p.dueMin_sort n U V)

lemma dueMin_iso (n : A.Neutral) (m : B.Neutral) (f : IsoA A.obj B.obj)
    (U : wCut v T A) :
    dueMin v T B (((v.reduce (-T) 0).map f.hom).push U) = dueMin v T A U := by
  refine le_antisymm (p.dueMin_push n m f.hom _) ?_
  have r := p.dueMin_push m n f.inv (((v.reduce (-T) 0).map f.hom).push U)
  rw [← Mor.seq_push, ← (v.reduce _ _).map_seq] at r
  simpa using r

end Period
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
