module

import Mathlib.MeasureTheory.Measure.Haar.Unique
public import OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange.Boyd
public import OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.LaurentPolynomial

/-!
# Ordinary integer polynomials

Also enlarging number of variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange
open AddMonoidAlgebra MeasureTheory LPoly

variable {n m : ℕ}

lemma ordinary_iff (p : LPoly qbar n) :
    Ordinary p ↔ ∀ e, (¬ 0 ≤ e → p.coeff e = 0) ∧ ∃ k : ℤ, p.coeff e = k := by
  simp only [Ordinary, Finsupp.mem_support_iff, forall_and]
  simp [not_imp_comm]

namespace Ordinary

variable {p q : LPoly qbar n}

lemma zero : Ordinary (0 : LPoly qbar n) := by
  rw [ordinary_iff]; exact fun _ => ⟨fun _ => rfl, 0, by simp⟩

lemma add (hp : Ordinary p) (hq : Ordinary q) : Ordinary (p+q) := by
  rw [ordinary_iff] at *
  intro e
  obtain ⟨he,k,hk⟩ := hp e
  obtain ⟨he',l,hl⟩ := hq e
  rw [coeff_add, Finsupp.add_apply]
  exact ⟨fun h => by rw [he h, he' h, zero_add], k+l, by rw [hk, hl, Int.cast_add]⟩

lemma neg (hp : Ordinary p) : Ordinary (-p) := by
  rw [ordinary_iff] at *
  intro e
  obtain ⟨he,k,hk⟩ := hp e
  rw [coeff_neg, Finsupp.neg_apply]
  exact ⟨fun h => by rw [he h, neg_zero], -k, by rw [hk, Int.cast_neg]⟩

lemma sub (hp : Ordinary p) (hq : Ordinary q) : Ordinary (p-q) :=
  sub_eq_add_neg p q ▸ hp.add hq.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → LPoly qbar n}
    (hf : ∀ i ∈ s, Ordinary (f i)) : Ordinary (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hf

lemma monomial {e : Fin n → ℤ} (he : 0 ≤ e) (k : ℤ) :
    Ordinary (single e (k : qbar)) := by
  rw [ordinary_iff]
  intro a
  rw [coeff_single, Finsupp.single_apply]
  split
  · subst a; exact ⟨fun h => (h he).elim, k, rfl⟩
  · exact ⟨fun _ => rfl, 0, by simp⟩

lemma one : Ordinary (1 : LPoly qbar n) := by
  rw [one_def, ← Int.cast_one (R := ↥qbar)]
  exact monomial le_rfl _

lemma mul (hp : Ordinary p) (hq : Ordinary q) : Ordinary (p*q) := by
  rw [← sum_coeff_single p, ← sum_coeff_single q, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine sum fun a ha => ?_
  rw [Finset.mul_sum]
  refine sum fun b hb => ?_
  obtain ⟨k,hk⟩ := hp.2 a
  obtain ⟨l,hl⟩ := hq.2 b
  rw [single_mul_single, hk, hl, ← Int.cast_mul]
  exact monomial (add_nonneg (hp.1 a ha) (hq.1 b hb)) _

lemma prod {ι : Type*} {s : Finset ι} {f : ι → LPoly qbar n}
    (hf : ∀ i ∈ s, Ordinary (f i)) : Ordinary (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one hf

lemma X (i : Fin n) : Ordinary (var i) := by
  rw [var, ← Int.cast_one (R := ↥qbar)]
  refine monomial (fun j => ?_) _
  simp only [Pi.zero_apply, Pi.single_apply]
  split <;> norm_num

end Ordinary

lemma eval_var {S : Type*} [CommSemiring S] [Algebra qbar S] (z : Fin n → Sˣ) (i : Fin n) :
    eval z (var i) = z i := by
  simp [var, eval_single, mon_single]

theorem Family.of_hypotheses : Family where
  ordinary j := by
    cases j with
    | zero => exact Ordinary.one
    | succ _ =>
      rw [lalin]
      exact .add (.prod (fun i _ => .add .one (.X _)))
        (.mul (.X _) (.prod fun i _ => .sub .one (.X _)))
  nonzero j := by
    intro h
    have he := congrArg (eval (fun _ => (1 : ℂˣ))) h
    match j with
    | 0 => simp [lalin] at he
    | 1 => norm_num [lalin, eval_var] at he
    | n+2 =>
      norm_num [lalin, eval_var] at he

/-- Exponent substitution, not necessarily additive or injective. -/
def expand (p : LPoly qbar n) (e : (Fin n → ℤ) → Fin m → ℤ) : LPoly qbar m :=
  ∑ a ∈ p.coeff.support, single (e a) (p.coeff a)

lemma Ordinary.expand {p : LPoly qbar n} (hp : Ordinary p)
    {e : (Fin n → ℤ) → Fin m → ℤ} (he : ∀ a, 0 ≤ a → 0 ≤ e a) :
    Ordinary (expand p e) := by
  refine .sum fun a ha => ?_
  obtain ⟨k,hk⟩ := hp.2 a
  rw [hk]
  exact .monomial (he a (hp.1 a ha)) _

lemma coeff_expand (p : LPoly qbar n) {e : (Fin n → ℤ) → Fin m → ℤ}
    (he : Set.InjOn e (↑p.coeff.support)) {a} (ha : a ∈ p.coeff.support) :
    (expand p e).coeff (e a) = p.coeff a := by
  rw [expand, coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem a ha]
  · simp
  · intro b hb hne
    rw [coeff_single, Finsupp.single_apply, ite_eq_right (fun h => hne (he hb ha h))]

lemma support_nonempty {p : LPoly qbar n} (hp : p ≠ 0) : p.coeff.support.Nonempty := by
  by_contra h
  apply hp
  rw [← sum_coeff_single p, Finsupp.sum, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]

lemma ne_of_mem {p : LPoly qbar n} {a} (ha : a ∈ p.coeff.support) : p ≠ 0 := by
  rintro rfl
  simp at ha

section Haar

open Measure

lemma mp_surj {G H : Type*}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasureSpace G] [BorelSpace G] [CompactSpace G]
    [IsAddHaarMeasure (volume : Measure G)] [IsProbabilityMeasure (volume : Measure G)]
    [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [MeasureSpace H] [BorelSpace H] [CompactSpace H]
    [IsAddHaarMeasure (volume : Measure H)] [IsProbabilityMeasure (volume : Measure H)]
    {f : G → H} (hf : Continuous f) (ha : ∀ x y, f (x+y) = f x + f y)
    (hs : Function.Surjective f) :
    MeasurePreserving f := by
  have : IsAddHaarMeasure (Measure.map f volume) :=
    isAddHaarMeasure_map volume (AddMonoidHom.mk' f ha) hf hs (by simp)
  have : IsProbabilityMeasure (Measure.map f volume) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  exact ⟨hf.measurable, isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

end Haar

attribute [local instance] torusProb

lemma extra_variables (p : LPoly qbar n) (hp : Ordinary p) (hp' : p ≠ 0) (h : n ≤ m) :
    ∃ q : LPoly qbar m, Ordinary q ∧ q ≠ 0 ∧ malog p = malog q ∧
      ∀ i, ∃ e ∈ q.coeff.support, 0 < e i := by
  let g : Fin n → Fin m := Fin.castLE h
  have hg : Function.Injective g := Fin.castLE_injective _
  let v (a : Fin n → ℤ) := Function.extend g a 0
  let e (a : Fin n → ℤ) := v a + 1
  have hv (a) (i) : v a (g i) = a i := hg.extend_apply ..
  have he (a) (ha : 0 ≤ a) (j) : 0 < e a j := by
    change 0 < v a j + 1
    refine add_pos_of_nonneg_of_pos ?_ (by decide)
    by_cases hj : j ∈ Set.range g
    · obtain ⟨i,rfl⟩ := hj; rw [hv]; exact ha i
    · unfold v; rw [Function.extend_apply' _ _ _ hj]; exact le_rfl
  have hi : Function.Injective e := by
    intro a b hab
    have : v a = v b := add_right_cancel hab
    exact funext fun i => by rw [← hv a i, ← hv b i, this]
  obtain ⟨a,ha⟩ := support_nonempty hp'
  have hea : e a ∈ (expand p e).coeff.support := by
    rw [Finsupp.mem_support_iff, coeff_expand _ hi.injOn ha]
    exact Finsupp.mem_support_iff.mp ha
  refine ⟨_, hp.expand (fun b hb i => (he b hb i).le), ne_of_mem hea, ?_,
    fun i => ⟨_,hea, he a (hp.1 a ha) i⟩⟩
  have mp : MeasurePreserving (fun t : Fin m → UnitAddCircle => t ∘ g) :=
    mp_surj (continuous_pi fun _ => continuous_apply _) (fun _ _ => rfl)
      (fun t => ⟨Function.extend g t 0, funext fun _ => hg.extend_apply ..⟩)
  rw [malog, malog, ← mp.map_eq, integral_map mp.measurable.aemeasurable
    ((continuous_torus_eval p).norm.measurable.log.aestronglyMeasurable)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp
  have hm (b) : mon (toUnit ∘ (t ∘ g)) b = mon (toUnit ∘ t) (v b) := by
    refine Fintype.prod_of_injective g hg _ _ ?_ ?_
    · intro j hj; unfold v; rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, zpow_zero]
    · intro i; rw [hv]; rfl
  have eq : eval (toUnit ∘ t) (expand p e) =
      eval (toUnit ∘ (t ∘ g)) p * mon (toUnit ∘ t) 1 := by
    rw [expand, map_sum, eval_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold e; rw [eval_single, mon_add, Units.val_mul, hm, mul_assoc]
  rw [eq, norm_mul, norm_mon_toUnit, mul_one]

lemma exact_vars {d : ℕ} {x : ℝ} (hx : x ∈ measures d) :
    ∃ p : LPoly qbar d, Ordinary p ∧ p ≠ 0 ∧ x = Real.exp (malog p) ∧
      ∀ i, ∃ e ∈ p.coeff.support, 0 < e i := by
  obtain ⟨_,h,p,hp,hp',rfl⟩ := hx
  obtain ⟨q,hq,hq',he,hi⟩ := extra_variables p hp hp' h
  exact ⟨q,hq,hq',congrArg Real.exp he,hi⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange
