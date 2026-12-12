module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.LowerSets
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Homogeneous ideals, Hilbert function and envelopes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

open MvPolynomial
open scoped MonomialOrder

open Cones

section

variable {σ K : Type*} [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Homogeneous (I : Ideal (MvPolynomial σ K)) :=
  I.IsHomogeneous (homogeneousSubmodule σ K)

variable {I J : Ideal (MvPolynomial σ K)} {p q : MvPolynomial σ K} {d : ℕ}

theorem decompose_eq (p : MvPolynomial σ K) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule σ K) p n : MvPolynomial σ K) =
      homogeneousComponent n p := decomposition.decompose'_apply p n

theorem component_mul (hp : p.IsHomogeneous d) (q : MvPolynomial σ K) (n : ℕ) :
    homogeneousComponent n (p * q) =
      if d ≤ n then p * homogeneousComponent (n-d) q else 0 := by
  rw [← decompose_eq, ← decompose_eq]
  exact DirectSum.coe_decompose_mul_of_left_mem _ _ hp

theorem Homogeneous.component (h : Homogeneous I) (hp : p ∈ I) (n : ℕ) :
    homogeneousComponent n p ∈ I :=
  homogeneousComponent_mem_of_mem h hp n

theorem homogeneous_of_mem (h : ∀ p ∈ I, ∀ n, homogeneousComponent n p ∈ I) :
    Homogeneous I := by
  intro n p hp
  rw [decompose_eq]
  exact h p hp n

theorem homogeneous_span {s : Set (MvPolynomial σ K)} (h : ∀ p ∈ s, ∃ d, p.IsHomogeneous d) :
    Homogeneous (Ideal.span s) :=
  Ideal.homogeneous_span _ _ h

theorem Homogeneous.plus (h : Homogeneous I) (g : Homogeneous J) :
    Homogeneous (I ⊔ J) := Ideal.IsHomogeneous.sup h g

variable (m : MonOrd σ)

theorem support_component (d) (p : MvPolynomial σ K) :
    (homogeneousComponent d p).support ⊆ p.support := by
  rw [support_homogeneousComponent]; exact Finset.filter_subset _ _

theorem Homogeneous.nf_component (h : Homogeneous I) (p : MvPolynomial σ K) (d) :
    nf m I (homogeneousComponent d p) = homogeneousComponent d (nf m I p) := by
  rw [nf_eq, ← map_sub]
  exact ⟨h.component (sub_nf_mem ..) _, fun _ he =>
    support_nf _ _ _ (support_component _ _ he)⟩

theorem Homogeneous.nf_hom (h : Homogeneous I) (hp : p.IsHomogeneous d) :
    (nf m I p).IsHomogeneous d := by
  rw [← homogeneousComponent_eq_self hp, h.nf_component]
  exact homogeneousComponent_isHomogeneous ..

theorem hom_monomial (e : σ →₀ ℕ) (c : K) :
    (monomial e c).IsHomogeneous e.degree :=
  isHomogeneous_monomial c rfl

theorem Homogeneous.row_hom (h : Homogeneous I) (e) :
    (row m I e).IsHomogeneous e.degree :=
  (hom_monomial ..).sub (h.nf_hom _ (hom_monomial ..))

open Module

theorem rank_split {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
    (f : A →ₗ[K] B) (U : Submodule K A) [Module.Finite K U] :
    finrank K (U.map f) + finrank K (U ⊓ f.ker : Submodule K A) = finrank K U := by
  have := (f.domRestrict U).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_eq, Submodule.range_subtype] at this

variable (K) in
theorem rank_restrictSupport {s : Set (σ →₀ ℕ)} (hs : s.Finite) :
    finrank K (restrictSupport K s) = s.ncard := by
  let := hs.fintype
  simpa using finrank_eq_card_basis (basisRestrictSupport K s)

instance [Finite σ] (d) : Module.Finite K (homogeneousSubmodule σ K d) := by
  rw [homogeneous_eq_restrict]
  let := (Finsupp.finite_of_degree_eq (σ := σ) d).fintype
  exact .of_basis (basisRestrictSupport ..)

variable (σ K) in
theorem rank_homogeneous [Finite σ] (d : ℕ) :
    finrank K (homogeneousSubmodule σ K d) = Nat.multichoose (Nat.card σ) d := by
  rw [← hist_univ, hist, Set.univ_inter, homogeneous_eq_restrict]
  exact rank_restrictSupport _ (Finsupp.finite_of_degree_eq d)

/-- Homogeneous piece. -/
def piece (I : Ideal (MvPolynomial σ K)) (d : ℕ) : Submodule K (MvPolynomial σ K) :=
  homogeneousSubmodule σ K d ⊓ I.restrictScalars K

theorem mem_piece :
    p ∈ piece I d ↔ p.IsHomogeneous d ∧ p ∈ I := .rfl

instance [Finite σ] (I : Ideal (MvPolynomial σ K)) (d) : Module.Finite K (piece I d) :=
  Submodule.finiteDimensional_of_le (show piece I d ≤ homogeneousSubmodule σ K d from inf_le_left)

/-- Ideal Hilbert function. -/
def ihf (I : Ideal (MvPolynomial σ K)) (d : ℕ) := finrank K (piece I d)

/-- Quotient Hilbert function. -/
def qhf (I : Ideal (MvPolynomial σ K)) (d : ℕ) :=
  Nat.multichoose (Nat.card σ) d - ihf I d

section
variable [Finite σ]

theorem qhf_add_ihf (I : Ideal (MvPolynomial σ K)) :
    qhf I + ihf I = Nat.multichoose (Nat.card σ) := by
  ext d
  refine Nat.sub_add_cancel ?_
  rw [← rank_homogeneous σ K]
  exact Submodule.finrank_mono inf_le_left

theorem qhf_image {A : Type*} [AddCommGroup A] [Module K A]
    (f : MvPolynomial σ K →ₗ[K] A) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.IsHomogeneous d → (f p = 0 ↔ p ∈ I)) :
    finrank K ((homogeneousSubmodule σ K d).map f) = qhf I d := by
  have he : homogeneousSubmodule σ K d ⊓ f.ker = piece I d := by
    ext p : 1
    exact and_congr_right (h p)
  have := rank_split f (homogeneousSubmodule σ K d)
  rw [he, rank_homogeneous] at this
  rw [qhf, ← this, ihf, Nat.add_sub_cancel]

theorem Homogeneous.hist_standard (h : Homogeneous I) :
    hist (standard m I) = qhf I := by
  ext d
  rw [← qhf_image (nf m I) d (fun _ _ => nf_eq_zero), hist,
    ← rank_restrictSupport K ((Finsupp.finite_of_degree_eq d).inter_of_right (standard m I))]
  apply congrArg (fun S : Submodule K (MvPolynomial σ K) => finrank K S)
  ext p : 1
  rw [mem_restrictSupport_iff, Set.subset_inter_iff,
    ← mem_restrictSupport_iff, ← mem_restrictSupport_iff, ← homogeneous_eq_restrict,
    mem_restrictSupport_iff]
  exact ⟨fun ⟨hs, hp⟩ => ⟨p, hp, nf_eq_self.mpr hs⟩,
    by rintro ⟨q, hq, rfl⟩; exact ⟨support_nf .., h.nf_hom _ hq⟩⟩

theorem Homogeneous.qhf_valid (h : Homogeneous I) : Valid 0 (qhf I) := by
  obtain ⟨m, -⟩ := exists_graded σ
  rw [← h.hist_standard m]
  exact standard_valid ..

end

open scoped Pointwise

/-- A component lies in V if this holds for suitable homogeneous multiples of
all generators. -/
theorem component_in {s : Set (MvPolynomial σ K)}
    {V : Submodule K (MvPolynomial σ K)}
    (h : ∀ q ∈ s, ∃ k, q.IsHomogeneous k ∧
      ∀ i, k+i = d → ∀ r : MvPolynomial σ K, r.IsHomogeneous i → q*r ∈ V)
    (hp : p ∈ Ideal.span s) :
    homogeneousComponent d p ∈ V := by
  suffices ∀ r, homogeneousComponent d (p * r) ∈ V by simpa using this 1
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨k, hk, hq⟩ := h _ hq
    intro r
    rw [component_mul hk]
    split
    · exact hq _ (by omega) _ (homogeneousComponent_isHomogeneous ..)
    · exact V.zero_mem
  | zero => simp
  | add _ _ _ _ hp hq =>
    intro r; rw [add_mul, map_add]; exact V.add_mem (hp r) (hq r)
  | smul a _ _ hp =>
    intro r; rw [smul_eq_mul, mul_comm a, mul_assoc]; exact hp _

theorem piece_span {s : Set (MvPolynomial σ K)} {k : ℕ}
    (hs : ∀ q ∈ s, q.IsHomogeneous k) (d) :
    piece (Ideal.span s) d =
      if k ≤ d then Submodule.span K s * homogeneousSubmodule σ K (d-k) else ⊥ := by
  refine le_antisymm (fun p hp => ?_) ?_
  · rw [← homogeneousComponent_eq_self (mem_piece.mp hp).1]
    refine component_in (fun q hq => ⟨k, hs q hq, ?_⟩) hp.2
    intro i hi r hr
    obtain rfl := hi
    rw [ite_eq_left le_self_add, Nat.add_sub_cancel_left]
    exact Submodule.mul_mem_mul (Submodule.subset_span hq) hr
  split
  · have hle : Submodule.span K s ≤ piece (Ideal.span s) k :=
      Submodule.span_le.mpr fun p hp => ⟨hs p hp, Ideal.subset_span hp⟩
    refine Submodule.mul_le.mpr fun p hp q hq => ?_
    obtain ⟨hh, hp'⟩ := mem_piece.mp (hle hp)
    refine mem_piece.mpr ⟨?_, (Ideal.span s).mul_mem_right q hp'⟩
    exact (show k+(d-k)=d by omega) ▸ hh.mul hq
  · exact bot_le

theorem piece_sup (hi : Homogeneous I) (hj : Homogeneous J) (d) :
    piece (I ⊔ J) d = piece I d ⊔ piece J d := by
  refine le_antisymm (fun p hp => ?_)
    (sup_le (fun p hp => ⟨hp.1, le_sup_left (a:=I) hp.2⟩)
      (fun p hp => ⟨hp.1, le_sup_right (b:=J) hp.2⟩))

  rw [← homogeneousComponent_eq_self (mem_piece.mp hp).1]
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (mem_piece.mp hp).2
  rw [map_add]
  exact Submodule.mem_sup.mpr
    ⟨_, ⟨homogeneousComponent_mem .., hi.component ha _⟩,
     _, ⟨homogeneousComponent_mem .., hj.component hb _⟩, rfl⟩

theorem ihf_sup [Finite σ] (hi : Homogeneous I) (hj : Homogeneous J)
    {A : Type*} [AddCommGroup A] [Module K A]
    (f : MvPolynomial σ K →ₗ[K] A) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.IsHomogeneous d → (f p = 0 ↔ p ∈ I)) :
    ihf (I ⊔ J) d = finrank K ((piece J d).map f) + ihf I d := by
  have hk : piece (I ⊔ J) d ⊓ f.ker = piece I d := by
    ext p : 1
    exact ⟨fun ⟨hp, hz⟩ => ⟨hp.1, (h p hp.1).mp hz⟩,
      fun hp => ⟨⟨hp.1, le_sup_left (a:=I) hp.2⟩, (h p hp.1).mpr hp.2⟩⟩
  have hz : (piece I d).map f = ⊥ :=
    eq_bot_iff.mpr <| Submodule.map_le_iff_le_comap.mpr fun p hp => (h p hp.1).mpr hp.2
  rw [ihf, ← rank_split f, hk, piece_sup hi hj, Submodule.map_sup, hz, bot_sup_eq, ihf]

theorem ihf_insert [Finite σ] (hi : Homogeneous I) (hp : p.IsHomogeneous d) :
    ∃ J : Ideal (MvPolynomial σ K), Homogeneous J ∧
      ihf (I ⊔ Ideal.span {p}) = delay d (qhf J) + ihf I := by
  let J : Ideal (MvPolynomial σ K) :=
    Submodule.comap (LinearMap.mulLeft _ p) I
  have hj (q) : q ∈ J ↔ p*q ∈ I := .rfl
  refine ⟨J, homogeneous_of_mem (fun q hq n => ?_), ?_⟩
  · rw [hj]
    have := hi.component ((hj q).mp hq) (d+n)
    rwa [component_mul hp, ite_eq_left le_self_add, Nat.add_sub_cancel_left] at this
  obtain ⟨m, -⟩ := exists_graded σ
  have hs : ∀ q ∈ ({p} : Set _), q.IsHomogeneous d := by simpa
  ext n
  rw [ihf_sup hi (homogeneous_span (fun q hq => ⟨d, hs q hq⟩)) (nf m I) n
    (fun _ _ => nf_eq_zero), Pi.add_apply, delay_apply, piece_span hs]
  by_cases hle : d ≤ n
  · rw [ite_eq_left hle, ite_eq_left hle, Submodule.span_singleton_mul, ← qhf_image
      (nf m I ∘ₗ LinearMap.mulLeft K p) (n-d)
      (fun q _ => (nf_eq_zero.trans (hj q).symm)), Submodule.map_comp]
    rfl
  · rw [ite_eq_right hle, ite_eq_right hle, Submodule.map_bot, finrank_bot]

variable [Finite σ]

theorem ihf_valid_finite {s : Finset (MvPolynomial σ K)}
    (h : ∀ q ∈ s, ∃ k ≤ d, q.IsHomogeneous k) :
    Valid d (ihf (Ideal.span (s : Set (MvPolynomial σ K)))) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have : ihf (⊥ : Ideal (MvPolynomial σ K)) = 0 := by
      ext i; rw [ihf, piece, Submodule.restrictScalars_bot, inf_bot_eq, finrank_bot];rfl
    rw [Finset.coe_empty, Ideal.span_empty, this]
    exact Valid.zero
  | @insert p s _ ih =>
    rw [Finset.coe_insert, Ideal.span_insert, sup_comm]
    obtain ⟨k, hk, hp⟩ := h _ (Finset.mem_insert_self _ _)
    have hs (q) (hq : q ∈ s) := h _ (Finset.mem_insert_of_mem hq)
    have hi : Homogeneous (Ideal.span (s : Set (MvPolynomial σ K))) := homogeneous_span fun q hq =>
      by obtain ⟨j, -, hj⟩ := hs q hq; exact ⟨j, hj⟩
    obtain ⟨J, hj, he⟩ := ihf_insert hi hp
    rw [he]
    exact ((hj.qhf_valid.delay k).mono (by omega)).add (ih hs)

theorem ihf_valid_span {s : Set (MvPolynomial σ K)}
    (h : ∀ q ∈ s, ∃ k ≤ d, q.IsHomogeneous k) :
    Valid d (ihf (Ideal.span s)) := by
  obtain ⟨t, ht, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).mp
    (IsNoetherian.noetherian (Ideal.span s))
  change Ideal.span s = Ideal.span ↑t at he
  rw [he]
  exact ihf_valid_finite (fun q hq => h q (ht hq))

theorem Homogeneous.ihf_valid (hi : Homogeneous I)
    {s : Set (MvPolynomial σ K)} (hs : Ideal.span s = I)
    (h : ∀ q ∈ s, q.totalDegree ≤ d) :
    Valid d (ihf I) := by
  let u := {p : MvPolynomial σ K | p ∈ I ∧ ∃ i ≤ d, p.IsHomogeneous i}
  have : Ideal.span u = I := by
    refine le_antisymm (Ideal.span_le.mpr fun p hp => hp.1) ?_
    refine hs.ge.trans (Ideal.span_le.mpr fun p hp => ?_)
    rw [← sum_homogeneousComponent p]
    refine Ideal.sum_mem _ fun i hi' => Ideal.subset_span ⟨hi.component ?_ i, i,
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')).trans (h p hp),
      homogeneousComponent_isHomogeneous ..⟩
    exact hs.le (Ideal.subset_span hp)
  rw [← this]
  exact ihf_valid_span fun _ hp => hp.2

theorem qhf_envelope {n : ℕ} (hn : Nat.card σ ≤ n)
    (hi : Valid d (ihf I)) :
    Envelope n (d+1) (qhf I) := by
  apply Envelope.of_add _ (hi.mono (Nat.le_succ d))
  rw [qhf_add_ihf]
  exact ((Tiny.multichoose _).mono hn (by omega)).envelope

theorem homogeneous_corner_bound {n : ℕ} (hn : Nat.card σ ≤ n)
    (hi : Homogeneous I)
    {s : Set (MvPolynomial σ K)} (hs : Ideal.span s = I)
    (h : ∀ q ∈ s, q.totalDegree ≤ d)
    {e} (he : e ∈ corners m I) :
    e.degree ≤ cost n (d+1) := by
  apply corner_bound _ he
  rw [hi.hist_standard]
  exact qhf_envelope hn (hi.ihf_valid hs h)

end

variable {σ K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Lift to degree 1. -/
def up (a : A) : Polynomial A := Polynomial.C a * Polynomial.X

/-- Homogeneous relations ideal. -/
def hrel (K : Type*) [Field K] [Algebra K A] (x : σ → A) :=
  rel K (up ∘ x)

theorem coeff_aeval_up (x : σ → A) (p : MvPolynomial σ K) (d : ℕ) :
    (aeval (up ∘ x) p).coeff d = aeval x (homogeneousComponent d p) := by
  induction p using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply K A (Polynomial A),
      Polynomial.algebraMap_eq, Polynomial.coeff_C,
      homogeneousComponent_of_mem (isHomogeneous_C _ a)]
    split <;> simp
  | add _ _ hp hq => rw [map_add, map_add, map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Function.comp_apply, up, ← mul_assoc, mul_comm p, component_mul (isHomogeneous_X ..)]
    cases d <;> simp [hp, mul_comm]

variable (x : σ → A)

theorem mem_hrel_iff (p : MvPolynomial σ K) :
    p ∈ hrel K x ↔ ∀ d, aeval x (homogeneousComponent d p) = 0 := by
  rw [hrel, mem_rel, Polynomial.ext_iff]
  simp [coeff_aeval_up]

theorem mem_hrel {p : MvPolynomial σ K} {d} (hp : p.IsHomogeneous d) :
    p ∈ hrel K x ↔ aeval x p = 0 := by
  rw [mem_hrel_iff]
  simp [homogeneousComponent_of_mem hp, apply_ite (aeval x)]

variable (K)

theorem homogeneous_hrel : Homogeneous (hrel K x) := by
  apply homogeneous_of_mem
  intro p hp d
  rw [mem_hrel x (homogeneousComponent_isHomogeneous ..)]
  exact (mem_hrel_iff x _).mp hp d

theorem qhf_hrel [Finite σ] (d) :
    qhf (hrel K x) d = Module.finrank K (products K x d) := by
  rw [← qhf_image (aeval x).toLinearMap d (fun _ hp => (mem_hrel x hp).symm),
    map_homogeneous]

theorem hrel_le_rel : hrel K x ≤ rel K x := by
  intro p hp
  rw [mem_rel, ← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun _ _ => (mem_hrel_iff x _).mp hp _

end OAI.NumberTheory.Transcendence.PeriodRelations.Groebner
