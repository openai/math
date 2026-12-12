module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Polynomial

import Mathlib.Data.Finsupp.Encodable
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-! # Constructibility by ultrapowers

* Countable-cover compactness for Stable families on Full domains.
* Galois equivariance.
* On finite powers of ℂ, Stable predicates have finite tests (vanishing
  of finitely many polynomials over ℚ).
* Scalar-valued Stable functions are piecewise rational.

We use a cardinality argument as in OAI.NumberTheory.Transcendence.ACF.Compactness,
here identifying an ultrapower surjectively. No syntax of formulas needed.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps

open Filter

section Identification

open Cardinal Polynomial

local notation "U" => uf.toFilter

-- Adapted proof ingredient from OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H.Proof
-- (closed_of_cover; we just need a single surjective cover).
private lemma closed {K : Type} [Field K] (q : (Option ℕ → ℂ) →+* K)
    (hq : Function.Surjective q) : IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root _ fun p hm hi => ?_
  have hp : p ∈ lifts q := by rw [lifts_iff_coeff_lifts]; exact fun _ => hq _
  obtain ⟨r, eq, hd, hr⟩ := lifts_and_degree_eq_and_monic hp hm
  let e (i : Option ℕ) : (Option ℕ → ℂ) →+* ℂ := Pi.evalRingHom _ i
  choose a ha using fun i => IsAlgClosed.exists_root (r.map (e i))
    (by rw [hr.degree_map, hd]; exact hi.degree_pos.ne')

  have hz : r.eval a = 0 := by
    funext i
    exact (eval_map_apply (p := r) (e i) a).symm.trans (ha i)
  exact ⟨q a, by rw [← eq, eval_map_apply, hz, map_zero]⟩

public instance : Nonempty Lens := by
  let q := Germ.coeRingHom (R := ℂ) U
  have hq : Function.Surjective q := fun x => Germ.inductionOn x fun y => ⟨y, rfl⟩
  let j := q.comp (algebraMap ℂ (Option ℕ → ℂ))
  have card : #ℂ = #(Germ U ℂ) := by
    refine (mk_le_of_injective j.injective).antisymm
      ((mk_le_of_surjective hq).trans ?_)
    rw [mk_arrow, lift_id, lift_id, mk_complex, mk_eq_aleph0 (Option ℕ),
      continuum_power_aleph0]
  have := closed q hq
  have : CharZero (Germ U ℂ) := charZero_of_injective_ringHom j.injective
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (mk_complex.symm ▸ aleph0_lt_continuum) (Cardinal.eq.mp card)
  exact ⟨e.symm.toRingHom.comp q, e.symm.surjective.comp hq,
    fun _ _ => e.symm.injective.eq_iff.trans Germ.coe_eq⟩

end Identification

public section

variable {α β ι : Type*} [Rel α] [Full α]

lemma realization (x : ℕ → α) :
    ∃ a, ∀ p : α → Prop, Stable p →
      (p a ↔ ∀ᶠ n in hyperfilter ℕ, p (x n)) := by
  obtain ⟨L⟩ := (inferInstance : Nonempty Lens)
  obtain ⟨y, hy, ey⟩ := Full.extend L (fun i => x (i.getD 0))
  exact ⟨y none, fun p hp => ((hp.sync L).ap hy).target.trans
    (eventually_congr (ey.mono fun _ e => iff_of_eq (congrArg p e)))⟩

lemma finite_subcover [Countable ι] (p : ι → α → Prop) (hp : ∀ i, Stable (p i))
    (h : ∀ a, ∃ i, p i a) :
    ∃ s : Finset ι, ∀ a, ∃ i ∈ s, p i a := by
  classical
  by_contra! hf
  have : Nonempty ι := (h (hf ∅).choose).nonempty
  obtain ⟨e, surj⟩ := exists_surjective_nat ι
  choose x hx using fun n => hf ((Finset.range n).image e)
  obtain ⟨a, ha⟩ := realization x
  obtain ⟨i, hi⟩ := h a
  obtain ⟨m, rfl⟩ := surj i

  obtain ⟨n, h₁, h₂⟩ := (((ha _ (hp _)).mp hi).and
    ((eventually_gt_atTop m).filter_mono Nat.hyperfilter_le_atTop)).exists
  exact hx n _ (Finset.mem_image_of_mem e (Finset.mem_range.mpr h₂)) h₁

lemma compactness (p : ℕ → α → Prop) (hp : ∀ i, Stable (p i))
    (hm : Monotone p) (h : ∀ a, ∃ i, p i a) :
    ∃ i, ∀ a, p i a := by
  obtain ⟨s, hs⟩ := finite_subcover p hp h
  refine ⟨s.sup id, fun a => ?_⟩
  obtain ⟨i, hi, h'⟩ := hs a
  exact hm (Finset.le_sup (f := id) hi) a h'

lemma Stable.finite_range [Rel β] [Discrete β] {f : α → β} (hf : Stable f) :
    (Set.range f).Finite := by
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  choose x hx using fun n => (e n).property
  obtain ⟨a, ha⟩ := realization x
  have h := (ha (fun b => f b = f a) (by ac_sync)).mp rfl
  obtain ⟨m, hm⟩ := h.exists
  obtain ⟨n, hn, hmn⟩ := (h.and
    ((eventually_gt_atTop m).filter_mono Nat.hyperfilter_le_atTop)).exists
  exact hmn.ne (e.injective (Subtype.ext ((hx m).symm.trans
    (hm.trans (hn.symm.trans (hx n))))))

/-! ## Galois invariance -/

@[expose]
def Lens.twist (L : Lens) (σ : ℂ ≃ₐ[ℚ] ℂ) : Lens where
  q := σ.toRingHom.comp L.q
  surj := σ.surjective.comp L.surj
  eq_iff x y := σ.injective.eq_iff.trans (L.eq_iff x y)

variable [Rel ι] [Discrete ι]

lemma simultaneous_fill (σ : ℂ ≃ₐ[ℚ] ℂ) (x : ι → ℂ) (L : Lens) :
    ∃ y z, Sync L y ∧ Sync (L.twist σ) z ∧
      y none = x ∧ z none = σ ∘ x ∧ y =ᶠ[edge] z := by
  choose y hy ey using fun i => Full.fill L (x i)
  let z t := if t = none then σ ∘ x else (fun i => y i t)
  have e : (fun t i => y i t) =ᶠ[edge] z :=
    edge_ne.mono fun _ h => (ite_eq_right h).symm
  refine ⟨fun t i => y i t, z, sync_pi hy, sync_pi fun i => ?_,
    funext ey, ite_eq_left rfl, e⟩
  have hz := (L.eq_iff (y i) (fun t => z t i)).mpr
    (e.mono fun _ h => congrFun h i)
  change σ (L.q _) = z none i
  rw [← hz, sync_complex.mp (hy i), ey, show z none = σ ∘ x from ite_eq_left rfl]
  rfl

lemma Stable.invariant [Rel β] [Discrete β]
    {f : (ι → ℂ) → β} (hf : Stable f) (σ : ℂ ≃ₐ[ℚ] ℂ) (x : ι → ℂ) :
    f (σ ∘ x) = f x := by
  obtain ⟨L⟩ := (inferInstance : Nonempty Lens)
  obtain ⟨y, z, hy, hz, rfl, h, e⟩ := simultaneous_fill σ x L
  obtain ⟨i, hei, hyi, hzi⟩ := (e.and
    (total_iff.mp (((hf.sync _).ap hy).flat.and ((hf.sync _).ap hz).flat)).2).exists
  rw [← h]
  exact hzi.symm.trans ((congrArg f hei.symm).trans hyi)

lemma Stable.equivariant {f : (ι → ℂ) → ℂ} (hf : Stable f)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (x : ι → ℂ) :
    f (σ ∘ x) = σ (f x) := by
  obtain ⟨L⟩ := (inferInstance : Nonempty Lens)
  obtain ⟨y, z, hy, hz, rfl, h, e⟩ := simultaneous_fill σ x L
  rw [← h, ← sync_complex.mp ((hf.sync _).ap hz), ← sync_complex.mp ((hf.sync _).ap hy)]
  exact congrArg σ ((L.eq_iff _ _).mpr (e.mono fun _ he => congrArg f he.symm))

lemma Stable.rational {f : (ι → ℂ) → ℂ} (hf : Stable f) (x : ι → ℂ) :
    f x ∈ IntermediateField.adjoin ℚ (Set.range x) := by
  apply (Fields.fixed_iff_mem _ _).mp
  intro σ

  have h : (σ.restrictScalars ℚ) ∘ x = x := funext fun i =>
    σ.commutes ⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  exact (hf.equivariant (σ.restrictScalars ℚ) x).symm.trans (congrArg f h)

open IntermediateField MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

omit [Rel ι] [Discrete ι] in
lemma conjugate_of_vanish_iff [Finite ι] {x y : ι → ℂ}
    (h : ∀ p : MvPolynomial ι ℚ, aeval x p = 0 ↔ aeval y p = 0) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ ∘ x = y := by
  let A := Algebra.adjoin ℚ (Set.range x)
  let K := adjoin ℚ (Set.range x)
  let f : MvPolynomial ι ℚ →ₐ[ℚ] A :=
    (aeval x).codRestrict A fun p => (aeval_range x).le ⟨p, rfl⟩
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨p, hp⟩ := (aeval_range x).ge a.property
    exact ⟨p, Subtype.ext hp⟩
  let g := f.liftOfSurjective hf (aeval y) fun p hp =>
    (h p).mp (congrArg Subtype.val (show f p = 0 from hp))
  have he (p) : g (f p) = aeval y p := AlgHom.liftOfSurjective_apply ..
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro a
    obtain ⟨p, rfl⟩ := hf a
    rw [he]
    exact fun hp => Subtype.ext ((h p).mpr hp)
  let g' : K →ₐ[ℚ] ℂ := IsFractionRing.liftAlgHom hg
  obtain ⟨σ, hσ⟩ := Fields.exists_extend_adjoin (Set.finite_range x) g'

  have hσ' (p : MvPolynomial ι ℚ) : σ (aeval x p) = aeval y p :=
    (hσ (algebraMap A K (f p))).trans
      ((IsFractionRing.lift_algebraMap hg _).trans (he p))
  exact ⟨σ, funext fun i => by simpa using hσ' (X i)⟩

local instance countable_poly (m : Type*) [Countable m] : Countable (MvPolynomial m ℚ) :=
  AddMonoidAlgebra.coeff_injective.countable

variable [Finite ι]

lemma Stable.finite_tests [Rel β] [Discrete β] {f : (ι → ℂ) → β}
    (hf : Stable f) :
    ∃ s : Finset (MvPolynomial ι ℚ), ∀ x y,
      (∀ p ∈ s, aeval x p = 0 ↔ aeval y p = 0) → f x = f y := by
  let P (p : MvPolynomial ι ℚ) (z : (ι → ℂ) × (ι → ℂ)) :=
    (aeval z.1 p = 0 ↔ aeval z.2 p = 0) → f z.1 = f z.2
  have hp (p) : Stable (P p) := by
    unfold P
    ac_sync
  have h (z) : ∃ p, P p z := by
    by_cases hz : ∀ p : MvPolynomial ι ℚ, aeval z.1 p = 0 ↔ aeval z.2 p = 0
    · obtain ⟨σ, he⟩ := conjugate_of_vanish_iff hz
      exact ⟨0, fun _ => (hf.invariant σ z.1).symm.trans (congrArg f he)⟩
    · obtain ⟨p, hn⟩ := not_forall.mp hz
      exact ⟨p, fun e => (hn e).elim⟩
  obtain ⟨s, hs⟩ := finite_subcover P hp h
  refine ⟨s, fun x y he => ?_⟩
  obtain ⟨p, hp, hh⟩ := hs (x,y)
  exact hh (he p hp)

omit [Rel ι] [Discrete ι] [Finite ι] in
lemma at_rat {x : ι → ℂ} {y : ℂ} (hy : y ∈ adjoin ℚ (Set.range x)) :
    ∃ p q : MvPolynomial ι ℚ, y = aeval x p / aeval x q := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.mp hy
  obtain ⟨p, rfl⟩ := (aeval_range x).ge ha
  obtain ⟨q, rfl⟩ := (aeval_range x).ge hb
  exact ⟨p, q, rfl⟩

lemma Stable.piecewise_rat {f : (ι → ℂ) → ℂ} (hf : Stable f) :
    ∃ s : Finset (MvPolynomial ι ℚ × MvPolynomial ι ℚ), ∀ x, ∃ z ∈ s,
      f x = aeval x z.1 / aeval x z.2 := by
  refine finite_subcover (fun (z : MvPolynomial ι ℚ × MvPolynomial ι ℚ) x =>
    f x = aeval x z.1 / aeval x z.2)
    (fun z => by ac_sync) fun x => ?_
  obtain ⟨p, q, h⟩ := at_rat (hf.rational x)
  exact ⟨(p, q), h⟩

omit [Rel ι] [Discrete ι] [Finite ι] in
lemma optionElim_eval (x : ι → ℂ) (y : ℂ) (p : MvPolynomial (Option ι) ℚ) :
    aeval (fun i => i.elim y x) p =
      ((optionEquivLeft _ _ p).map (aeval x).toRingHom).eval y := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ h₁ h₂ => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, h₁, h₂]
  | mul_X _ i h =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, aeval_X, h]
    cases i <;> simp

lemma Stable.sample_poly {r : (ι → ℂ) → ℂ → Prop} (hr : Stable r) :
    ∃ s : Finset (Polynomial (MvPolynomial ι ℚ)), ∀ x, (∃ y, r x y) →
      ∃ p ∈ s, ∃ y ∈ (p.map (aeval x).toRingHom).roots, r x y := by
  classical
  let f (z : Option ι → ℂ) := r (fun i => z (some i)) (z none)
  obtain ⟨s, hs⟩ := Stable.finite_tests (f := f) (by unfold f; ac_sync)
  let P := optionEquivLeft ℚ ι
  let t := Finset.range ((∑ p ∈ s, (P p).natDegree) + 1)
  let Q (n : ℕ) : Polynomial (MvPolynomial ι ℚ) :=
    Polynomial.X - Polynomial.C (n : MvPolynomial ι ℚ)
  refine ⟨s.image P ∪ t.image Q, ?_⟩
  rintro x ⟨y, hy⟩
  let R p := ((P p).map (aeval x).toRingHom).roots
  by_cases h : ∃ p ∈ s, y ∈ R p
  · obtain ⟨p, hp, hpy⟩ := h
    exact ⟨P p, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp), y, hpy, hy⟩
  have hc : (s.biUnion (fun p => (R p).toFinset)).card < (t.image (Nat.cast : ℕ → ℂ)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective]
    unfold t
    rw [Finset.card_range, Nat.lt_succ_iff]

    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ =>
      (R p).toFinset_card_le.trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  obtain ⟨z, hz, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
  refine ⟨Q k, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk), k, ?_, ?_⟩
  · have e : ((Q k).map (aeval x).toRingHom) = Polynomial.X - Polynomial.C (k : ℂ) :=
      by simp [Q]
    rw [e, Polynomial.roots_X_sub_C]
    simp
  · refine Eq.mp (hs (fun i => i.elim y x) (fun i => i.elim k x) ?_) hy
    intro p hp
    rw [optionElim_eval, optionElim_eval]
    by_cases e : ((P p).map (aeval x).toRingHom) = 0
    · unfold P at e; rw [e]; simp
    · exact iff_of_false
        (fun he => h ⟨p, hp, (Polynomial.mem_roots e).mpr he⟩)
        (fun he => hn (Finset.mem_biUnion.mpr ⟨p, hp,
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots e).mpr he)⟩))

end

end OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps
