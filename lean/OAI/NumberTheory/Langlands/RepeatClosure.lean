module

public import OAI.NumberTheory.Langlands.RepeatBasic
import OAI.NumberTheory.Langlands.RepeatPull
import OAI.NumberTheory.Langlands.LMS.GradingRules

/-!
# Invariant descent for repeated LMS rows

Factor a stable composite through an intermediate value (project after
shearing). Gate invariance implies all matrix units stable. Descend via
one coordinate, and the other coordinate inclusions and projections are
then automatically stable. No boundedness needed in a tight LMS.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace LMS

variable {C : Ac} [Tensor C] [Rows C]
    (S : LMS C) {A B D : Row C}

private theorem factor (h : A.Same B) (k : B.Same D)
    {x : S A} {z : S D} {f : Mor A.obj B.obj} {g : Mor B.obj D.obj}
    (s : S.Stable (h.trans k) x (f ≫ₐ g) z) :
    ∃ y, S.Stable h x f y ∧ S.Stable k y g z := by
  obtain ⟨u, r⟩ := S.exists_stable_source k g z
  let e := (Row.Iso.shear h f).trans (.sumComm h)
  let w := S.act e (S.sum h x u)
  refine ⟨S.proj h.symm w, ?_, ?_⟩
  · have t := (S.stable_inl h x u).seq ((S.stable_act _ e).seq (S.stable_proj _ w))
    simpa [e, Row.Iso.sumComm, Row.Iso.shear, bip.shear, bip.swap, Mor.seq_add, Mor.add_seq] using t
  · unfold w
    rw [S.stable_from_proj, S.stable_act_left_iff, S.stable_from_sum]
    simpa [e, Row.Iso.sumComm, Row.Iso.shear, bip.shear, bip.swap, Mor.seq_add, Mor.add_seq] using
      And.intro s r

private theorem elementary {I : Type} [Fintype I] [DecidableEq I] (i j : I) :
    ∃ g : MatIso I I, g.mat = 1 + Matrix.single j i 1 := by
  refine ⟨MatIso.ofInverse _ (1 + Matrix.single j i (if i = j then -1/2 else -1)) ?_ ?_, rfl⟩
  all_goals
    rw [add_mul, one_mul, mul_add, mul_one, add_assoc]
    by_cases h : i = j
    · subst j
      rw [Matrix.single_mul_single_same, ite_eq_left rfl, ← Matrix.single_add, ← Matrix.single_add]
      norm_num
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, ite_eq_right h, add_zero, ← Matrix.single_add]
      norm_num

variable {I : Type} [Finite I] [Nonempty I]

private lemma diag [DecidableEq I] (A : Row C) (i j : I) :
    A.repIncl i ≫ₐ A.repProj j = if i = j then aid _ else 0 := by
  split
  · subst j
    exact (A.repData I).diag _
  · exact (A.repData I).off ‹_›

private theorem elementary_gate [QLinear C] (A : Row C) (i j : I) :
    ∃ g : MatIso I I, (A.gate g).hom = aid _ + A.repProj i ≫ₐ A.repIncl j := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨g, h⟩ := elementary i j
  refine ⟨g, A.rep_ext_in fun k => A.rep_ext_out fun l => ?_⟩
  rw [A.gate_entry, h]
  by_cases w : j = k <;> simp [Matrix.one_apply, Matrix.single_apply, add_smul, Mor.add_seq,
    Mor.seq_add, diag, w, eq_comm]

private lemma rep_stable (x : S A) (i : I) :
    S.Stable (by rfl) (S.rep I x) (A.repProj i) x ∧
    S.Stable (by rfl) x (A.repIncl i) (S.rep I x) := by
  let W : Row C := 1
  have u := S.stable_act (S.mul 0 x) (.oneMul A)
  have v := S.stable_act_inv (S.mul 0 x) (.oneMul A)
  rw [S.act_oneMul] at u v
  constructor
  · erw [rep, S.stable_act_left_iff, A.repsMul_proj]
    have hw : (W.reps I).Same W := rfl
    exact ((S.stable_zero_zero hw _).whisker_right x).seq u
  · have a : A.repIncl i =
        (tLUnit A.obj).inv ≫ₐ W.repIncl i ▷ₐ A.obj ≫ₐ (A.repsMul I).hom := by
      classical
      apply A.rep_ext_in
      intro j
      rw [Mor.seq_assoc, Mor.seq_assoc, A.repsMul_proj, ← Mor.seq_assoc (W.repIncl i ▷ₐ A.obj)]
      erw [← (tRight A.obj).map_seq, diag, diag]
      split <;> simp
      erw [Mor.aid_seq, IsoA.inv_hom]
    rw [a, rep, ← Mor.seq_assoc]
    have hw : W.Same (W.reps I) := rfl
    exact (v.seq ((S.stable_zero_zero hw _).whisker_right x)).seq (S.stable_act _ _)

private lemma by_coords (x y : S (A.reps I))
    (h : ∀ i, S.Stable .rfl x (A.repProj i ≫ₐ A.repIncl i) y) : x ≤ y := by
  classical
  let := Fintype.ofFinite I
  have e : ∑ i : I, A.repProj i ≫ₐ A.repIncl i = aid (A.reps I).obj :=
    (A.repData I).total
  rw [← S.stable_aid, ← e]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

private lemma descent [QLinear C] {x : S (A.reps I)} (h : ∀ g : MatIso I I, S.gate g x = x) :
    ∃ y : S A, S.rep I y = x := by
  classical
  have matrix (i j : I) : S.Stable .rfl x (A.repProj i ≫ₐ A.repIncl j) x := by
    obtain ⟨g, hg⟩ := elementary_gate A i j
    have t := S.stable_act x (A.gate g)
    unfold gate at h
    rw [h, hg] at t
    simpa using t.sub (S.stable_aid_refl x)
  let j := Classical.ofNonempty (α := I)
  have d : A.Same (A.reps I) := rfl
  obtain ⟨y, p, q⟩ := factor S d.symm d (matrix j j)
  refine ⟨y, le_antisymm (by_coords S _ _ fun i => ?_) (by_coords S _ _ fun i => ?_)⟩
  · refine (rep_stable S y i).1.seq (k := d) ?_
    have t := q.seq (matrix j i)
    rwa [← Mor.seq_assoc, diag, ite_eq_left rfl, Mor.aid_seq] at t
  · have t := (matrix i j).seq p
    rw [Mor.seq_assoc, diag, ite_eq_left rfl, Mor.seq_aid] at t
    exact t.seq (rep_stable S y i).2

end LMS

public theorem repDescent : RepDescent where
  fixed _ h := LMS.descent _ h

end OAI.NumberTheory.Langlands
