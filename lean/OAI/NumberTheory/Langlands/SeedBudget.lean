module

public import OAI.NumberTheory.Langlands.RealizationCell
public import OAI.NumberTheory.Langlands.LMS.Seeds
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
import OAI.NumberTheory.Langlands.LMS.TestGeometry
import OAI.NumberTheory.Langlands.LMS.TestMul
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.PullMore
public import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.CAT0ConeTranslation
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Requests as synchronized seeds

Extend the budget from centered split inputs to arbitrary split inputs.
Then use cell presentations.
-/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands

open MeasureTheory

namespace LMS

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A : Row C}

section
variable [S.Cone]

lemma rk_addCone (x y : S A) : rk (coneAdd x y) = rk x + rk y := by
  have h := pairing_coneAdd_ge x y (shift 0 1)
  have k := pairing_coneAdd_ge x y (shift 0 (-1))
  simp only [pairing_shift_right, rk_zero, pairing_zero] at h k
  linarith

lemma coneAdd_shift_r (x y : S A) (t : ℝ) :
    coneAdd x (shift y t) = shift (coneAdd x y) t := by
  symm
  apply eq_coneAdd <;>
    simp only [pairing_shift, pairing_shift_right, rk_shift, rk_zero, mass, rk_addCone,
      pairing_coneAdd_left, pairing_coneAdd_right, pairing_coneAdd_self] <;>
    linarith

end

end LMS

namespace ArithmeticIntersections.Requests

open Langlands

open Langlands.LMS

variable {C : Ac.{0}} [Tensor C] [Rows C] {G : SG.{0,0}}
  {L : LabelCat C G} [L.Law] {S : LMS C} {I : Type} {M T : I → LMS L.cat}
  (q : Requests L M)
  (e : ∀ i, S.Embedding ((M i).pull L.inclR))
  (p : S.Section) (R : ∀ i, (M i).Solar (T i))
  {A : Row C} {s : G} {X : ∀ i, M i (L.sensorRow s)} {c : ℝ}

@[expose] def Broadcast {D} (x : ∀ i, M i D) (c : ℝ) : Prop :=
  ∃ (A : Row C) (s : G) (g : (L.cell A s).Iso D)
    (f : S A) (X : ∀ i, M i (L.sensorRow s)), S.Split f ∧ q.cap s X c ∧
    ∀ i, x i = (M i).act g (target e f X i)

lemma broadcast_sensor (hx : q.cap s X c) : q.Broadcast e X c :=
  ⟨1, s, L.cellSensor s, 0, X, .zero _, hx, fun i => by
    rw [target, (e i).map_zero, L.act_cellSensor]⟩

lemma broadcast_old (A) (f : S A) (hf : S.Split f) :
    q.Broadcast e (fun i => (e i f : M i (L.inclR.row A))) 0 :=
  ⟨A, G.one, L.cellOld A, f, 0, hf, q.zero _, fun _ => (L.act_cellOld ..).symm⟩

@[expose] def seeds [S.Cone] [∀ i, (M i).Cone] : Seeds M where
  cap := q.Broadcast e
  test {D} m := by
    obtain ⟨g, y, h⟩ := L.test_cell m (L.present D)
    refine ⟨_, _, g, y.eval S, 0, y.split _, q.zero _, fun i => ?_⟩
    have he : e i (y.eval S) = _ := (e i).toSolar.map_test y
    rw [target, he]
    exact h (M i)
  mul hx hy := by
    obtain ⟨A, s, g, f, X, hf, hx, h⟩ := hx
    obtain ⟨B, r, k, z, Y, hz, hy, h'⟩ := hy
    refine ⟨_, _, (L.cellMul A B s r).symm.trans (g.mul k), _, _,
      hf.mul hz, q.mul hx hy, fun i => ?_⟩
    dsimp only
    rw [h, h', target, target, target, (e i).map_mul,
      ← L.act_cellMul, (M i).act_trans, (M i).act_symm_act, (M i).act_mul]
  scale hx t ht := by
    obtain ⟨A, s, g, f, X, hf, hx, h⟩ := hx
    obtain ⟨d, hd⟩ := q.scale hx t ht
    refine ⟨d, A, s, g, _, _, hf.dilate ht.le, hd, fun i => ?_⟩
    dsimp only
    rw [h, target, target, ((e i).isometry A).dilate ((e i).map_zero _),
      (M i).mul_dilate, (M i).act_dilate]

lemma target_rk (hx : q.cap s X c) (f : S A) (i) :
    rk (target e f X i) = rk f := by
  rw [target, (M i).rk_mul, (q.centered hx i).rk_eq, add_zero, (e i).rk_map]

variable (i : I) (g : (L.cell A s).Iso (L.cell A s))

lemma test_rk (y : S A) : rk (test e i g y) = rk y := by
  rw [test, (M i).rk_act, (M i).rk_mul, (M i).rk_zero, add_zero, (e i).rk_map]

lemma target_shift (f : S A) (t : ℝ) :
    target e (shift f t) X i = shift (target e f X i) t := by
  rw [target, (e i).map_shift, (M i).shift_mul, target]

lemma test_shift (y : S A) (t : ℝ) :
    test e i g (shift y t) = shift (test e i g y) t := by
  rw [test, (e i).map_shift, (M i).shift_mul, (M i).act_shift, test]

lemma test_zero : test e i g 0 = 0 := by
  rw [test, (e i).map_zero, (M i).mul_zero_zero, (M i).act_zero]

lemma test_isometry : Isometry (test e i g) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [test, test, (M i).dist_act, (M i).dist_mul_left, (e i).dist_map]

section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Ω → LMS L.cat} [∀ ω, (V ω).Pure] (d : (M i).Disintegration μ V)
  [S.Pure]

private lemma shifted_center (x : S A) :
    (M i).Centered (e i (shift x (-rk x))) :=
  ((M i).pull_centered _ _).mp (((e i).toSolar.centered_iff _).mpr (S.centered_shift x))

lemma target_deter (hx : q.cap s X c) (f : S A) :
    ∀ᵐ ω ∂μ, rk (d.rep (target e f X i) ω) = rk f := by
  have h := ((d.rel_rep (target e f X i)).shift (-rk f)).centered_iff
  rw [← target_shift, target] at h
  filter_upwards [h.mp ((shifted_center e i f).mul (q.centered hx i))] with ω hω
  simpa [rk_shift, ← sub_eq_add_neg, sub_eq_zero] using hω

lemma test_deter (y : S A) : ∀ᵐ ω ∂μ, rk (d.rep (test e i g y) ω) = rk y := by
  have h := ((d.rel_rep (test e i g y)).shift (-rk y)).centered_iff
  rw [← test_shift, test] at h
  filter_upwards [h.mp (((shifted_center e i y).mul ((M i).centered_zero _)).act g)] with ω hω
  simpa [rk_shift, ← sub_eq_add_neg, sub_eq_zero] using hω

variable [S.Cone] [∀ j, (M j).Cone] [Fintype I] [JTheory.{0}]

/-- Reintroduce means in the tests, still in old-pair form. -/
lemma budget_full (b : q.BudgetAt e p.val R i d)
    {f y : S A} (hf : S.Split f) (hy : S.Split y) (hx : q.cap s X c) :
    ∀ᵐ ω ∂μ,
      (∑ j, (R j).J (target e f X j) (R j (test e j g y))) -
        pairing (d.rep (target e f X i) ω)
          (d.rep (test e i g (coneAdd (p A) (dilate (Fintype.card I) y))) ω)
      ≤ c - pairing f (p A) := by
  let N : ℝ := Fintype.card I
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have h := b _ _ (hf.shift (-rk f)) (by simp [rk_shift])
    (hy.shift (-rk y)) (by simp [rk_shift]) hx g
  rw [dilate_shift y hN, coneAdd_shift_r] at h
  simp_rw [test_shift, target_shift] at h
  let z := coneAdd (p A) (dilate N y)
  have price (j) :
      (R j).J (shift (target e f X j) (-rk f))
          (R j (shift (test e j g y) (-rk y))) =
      (R j).J (target e f X j) (R j (test e j g y)) - rk f * rk y := by
    rw [(R j).map_shift, (R j).laws.J_shift_right, (R j).laws.J_shift_left, rk_shift,
        q.target_rk e hx, mass, (R j).laws.rank, test_rk]
    ring
  simp_rw [price, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hz : rk z = rk (p A) + N * rk y := by
    rw [show z = _ from rfl, rk_addCone]
    have ht := rk_dilate y hN
    simp only [rk_zero, sub_zero] at ht
    rw [ht]
  filter_upwards [h,
    (d.rel_rep (target e f X i)).shift (-rk f),
    (d.rel_rep (test e i g z)).shift (N * -rk y),
    q.target_deter e i d hx f, test_deter e i g d z] with ω h hf' hz' df dz
  rw [hf', hz', pairing_shift, pairing_shift_right, pairing_shift, rk_shift,
      df, dz, hz, mass, rk_zero, rk_zero] at h
  linarith only [h]

end

@[expose] def sky (i : I) : (M i).Section :=
  L.cellSection ((e i).toSolar.sectionMap p)

lemma sky_cell : sky e p i (L.cell A s) = (M i).mul (e i (p A)) 0 :=
  L.cellSection_cell _ _ _

lemma sky_test : test e i g (p A) = sky e p i (L.cell A s) := by
  rw [test, ← sky_cell e p, (sky e p i).act]

lemma sky_pair (hx : q.cap s X c) (f : S A) :
    pairing (target e f X i) (sky e p i (L.cell A s)) = pairing f (p A) := by
  rw [target, sky_cell, (M i).pairing_mul, ((e i).isometry _).pairing ((e i).map_zero _),
      pairing_zero, ((M i).centered_zero _).cross_right, (q.centered hx i).cross_right]
  ring

variable [S.Cone] [∀ j, (M j).Cone] [S.Pure] [Fintype I] [JTheory.{0}]

lemma seeds_budget (b : q.Budget e p.val R) :
    (q.seeds e).Budget R (fun j => (sky e p j).val) := by
  intro i
  obtain ⟨Ω, _, μ, _, V, d, hc, hp, b⟩ := b i
  refine ⟨Ω, _, μ, _, V, d, hc, hp, ?_⟩
  rintro D x c ⟨A, s, k, f, X, hf, hx, he⟩ m
  obtain ⟨j, n, hm⟩ := L.test_cell m k
  let y := n.eval S
  let g := j.trans k.symm
  have hy (ℓ) : m.eval (M ℓ) = (M ℓ).act k (test e ℓ g y) := by
    have et : e ℓ y = _ := (e ℓ).toSolar.map_test n
    unfold g
    rw [test, et, (M ℓ).act_trans, (M ℓ).act_act_symm, hm]
  have hj (ℓ) :
      (R ℓ).J (x ℓ) (R ℓ (m.eval (M ℓ))) =
        (R ℓ).J (target e f X ℓ) (R ℓ (test e ℓ g y)) := by
    rw [he, hy, (R ℓ).map_act, (R ℓ).laws.J_act]
  simp_rw [hj]
  have hz := (M i).act_zero k
  have ha := (M i).isometry_act k
  have ht := test_isometry e i g
  have htz := test_zero e i g
  rw [he i, ← (sky e p i).act k, ha.pairing hz, q.sky_pair e p i hx, hy i,
    ← ha.dilate hz, ← ha.coneAdd hz, ← sky_test e p i g, ← ht.dilate htz, ← ht.coneAdd htz]
  have h := q.budget_full e p R i g d b hf (y := y) (n.split S) hx
  filter_upwards [h, (d.rel_rep (target e f X i)).act k,
    (d.rel_rep (test e i g (coneAdd (p A) (dilate (Fintype.card I) y)))).act k] with ω h₁ h₂ h₃
  rw [h₂, h₃, ((V ω).isometry_act k).pairing ((V ω).act_zero _)]
  linarith only [h₁]

end ArithmeticIntersections.Requests
end OAI.NumberTheory.Langlands
