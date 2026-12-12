module

public import Mathlib.NumberTheory.NumberField.CMField

/-!
# CM types

This file adds the finite hypercube of CM types on a CM field
(`NumberField.IsCMField`). It will be used for abelian periods in papers
2 and 3. The convention here, on **homology**, is that a place in the type
contributes to holomorphic periods. Its eigenspace complex structure
is +i; the corresponding Hodge weight p on homology is -1.

* `CMType E`, `p.delta` (indicator), `p.weight` (+i or −i).
* `CMType.linearize`: any additive-group invariant of a type satisfying
  the polarization and (holomorphic) rectangle relations is **linear**
  in the indicator over ℤ. This does not require the target group to be
  torsion-free.
* `CMType.Pure`: a criterion that a homology vector with coefficients in
  E be of pure type p at every embedding, expressed in terms of a complex
  structure matrix and not requiring a field action on the space. This
  will let us transport invariants on types via ordinary rational Hodge
  maps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential

open NumberField
open scoped Classical

/-- A CM type is a set of embeddings such that complex conjugation
interchanges the set and its complement. -/
structure CMType (E : Type*) [Field E] where
  carrier : Set (E →+* ℂ)
  star_mem_iff_carrier : ∀ x, star x ∈ carrier ↔ x ∉ carrier

namespace CMType

variable {E F : Type*} [Field E] [Field F]

instance : SetLike (CMType E) (E →+* ℂ) where
  coe := carrier
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl

@[ext]
lemma ext {p q : CMType E} (h : ∀ x, x ∈ p ↔ x ∈ q) : p = q :=
  SetLike.ext h

@[simp] lemma mem_mk (s : Set (E →+* ℂ)) (h) (x : E →+* ℂ) :
    x ∈ mk s h ↔ x ∈ s := Iff.rfl

@[simp] lemma star_mem_iff (p : CMType E) (x) :
    star x ∈ p ↔ x ∉ p :=
  p.star_mem_iff_carrier x

instance : Compl (CMType E) where
  compl p := ⟨(p : Set (E →+* ℂ))ᶜ, fun x => not_congr (p.star_mem_iff x)⟩

@[simp] lemma mem_compl (p : CMType E) (x) : x ∈ pᶜ ↔ x ∉ p :=
  Iff.rfl

@[simp] lemma compl_compl (p : CMType E) : pᶜᶜ = p :=
  ext fun _ => not_not

/-- Induced CM type, by pullback along the restriction on embeddings. -/
def pull (p : CMType E) (f : E →+* F) : CMType F where
  carrier := {x | x.comp f ∈ p}
  star_mem_iff_carrier x := p.star_mem_iff (x.comp f)

@[simp] lemma mem_pull (p : CMType E) (f : E →+* F) (x) :
    x ∈ p.pull f ↔ x.comp f ∈ p :=
  Iff.rfl

lemma pull_conj [NumberField E] [IsCMField E] (p : CMType E) :
    p.pull (IsCMField.complexConj E) = pᶜ := by
  ext x
  rw [mem_pull, mem_compl, ← star_mem_iff]
  congr! 1
  ext
  simp [RingHom.star_apply]

/-! ## Functions of a CM type -/

/-- Indicator. -/
def delta (p : CMType E) (x : E →+* ℂ) : ℤ := if x ∈ p then 1 else 0

lemma delta_of_mem {p : CMType E} {x} (h : x ∈ p) : p.delta x = 1 :=
  ite_eq_left h

lemma delta_of_notMem {p : CMType E} {x} (h : x ∉ p) : p.delta x = 0 :=
  ite_eq_right h

@[simp] lemma delta_star (p : CMType E) (x) : p.delta (star x) = 1 - p.delta x := by
  by_cases x ∈ p <;> simp [delta, *]

@[simp] lemma delta_compl (p : CMType E) : pᶜ.delta = 1 - p.delta := by
  funext x
  by_cases x ∈ p <;> simp [delta, *]

@[simp] lemma delta_pull (p : CMType E) (f : E →+* F) (x) :
    (p.pull f).delta x = p.delta (x.comp f) := by
  simp [delta]

lemma delta_injective : Function.Injective (delta (E := E)) := by
  intro p q e
  ext x
  have := congrFun e x
  simp only [delta] at this
  split_ifs at this <;> simp_all

/-- Complex structure eigenvalue. -/
def weight (p : CMType E) (x : E →+* ℂ) : ℂ :=
  if x ∈ p then Complex.I else -Complex.I

lemma weight_of_mem {p : CMType E} {x} (h : x ∈ p) : p.weight x = Complex.I :=
  ite_eq_left h

lemma weight_of_notMem {p : CMType E} {x} (h : x ∉ p) :
    p.weight x = -Complex.I :=
  ite_eq_right h

@[simp] lemma weight_star (p : CMType E) (x) : p.weight (star x) = -p.weight x := by
  by_cases x ∈ p <;> simp [weight, *]

@[simp] lemma weight_compl (p : CMType E) : pᶜ.weight = -p.weight := by
  funext x
  by_cases x ∈ p <;> simp [weight, *]

@[simp] lemma weight_pull (p : CMType E) (f : E →+* F) (x) :
    (p.pull f).weight x = p.weight (x.comp f) := by
  simp [weight]

@[simp] lemma conj_weight (p : CMType E) (x) :
    starRingEnd ℂ (p.weight x) = -p.weight x := by
  unfold weight
  split <;> simp

@[simp] lemma weight_ne_zero (p : CMType E) (x) : p.weight x ≠ 0 := by
  unfold weight
  split <;> simp

@[simp] lemma weight_mul_weight (p : CMType E) (x) : p.weight x * p.weight x = -1 := by
  unfold weight
  split <;> simp

lemma weight_injective : Function.Injective (weight (E := E)) := by
  intro p q e
  ext x
  have := congrFun e x
  simp only [weight] at this
  split_ifs at this <;> simp_all
  all_goals have := congrArg Complex.im this; norm_num at this

lemma weight_eq (p : CMType E) (x) : p.weight x = (2 * (p.delta x : ℂ) - 1) * Complex.I := by
  unfold weight delta
  split <;> push_cast <;> ring

lemma weight_rectangle {p q r s : CMType E} (h : p.delta + q.delta = r.delta + s.delta) :
    p.weight + q.weight = r.weight + s.weight := by
  funext x
  have h' : (p.delta x : ℂ) + (q.delta x : ℂ) = (r.delta x : ℂ) + (s.delta x : ℂ) := by
    exact_mod_cast show p.delta x + q.delta x = _ from congrFun h x
  simp only [Pi.add_apply, weight_eq]
  linear_combination 2 * Complex.I * h'

/-! ## Hypercube -/

open InfinitePlace

instance [NumberField E] : Finite (CMType E) :=
  Finite.of_injective carrier SetLike.coe_injective

private lemma place_star (x : E →+* ℂ) :
    InfinitePlace.mk (star x) = InfinitePlace.mk x :=
  mk_conjugate_eq x

instance [IsTotallyComplex E] : Nonempty (CMType E) := by
  exact ⟨⟨{x | (InfinitePlace.mk x).embedding = x}, fun x => by
    have ne : star x ≠ x := IsTotallyComplex.complexEmbedding_not_isReal x
    simp only [Set.mem_ofPred_eq, place_star]
    rcases embedding_mk_eq x with h | h
    · simp [h, Ne.symm ne]
    · change _ = star x at h
      simp [h, ne]⟩⟩

lemma exists_mem [IsTotallyComplex E] (x : E →+* ℂ) : ∃ p : CMType E, x ∈ p := by
  obtain ⟨p⟩ : Nonempty (CMType E) := inferInstance
  by_cases h : x ∈ p
  · exact ⟨p, h⟩
  · exact ⟨pᶜ, h⟩

/-- Each infinite place has a unique representative in a given type. -/
def equivPlace (p : CMType E) : p ≃ InfinitePlace E :=
  Equiv.ofBijective (fun x => InfinitePlace.mk x.1) (by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
      change x ∈ p at hx
      change y ∈ p at hy
      rcases mk_eq_iff.mp e with rfl|rfl
      · rfl
      · exact False.elim ((p.star_mem_iff x).mp hy hx)
    · intro i
      by_cases h : i.embedding ∈ p
      · exact ⟨⟨_, h⟩, i.mk_embedding⟩
      · exact ⟨⟨_, (p.star_mem_iff _).mpr h⟩, (place_star _).trans i.mk_embedding⟩)

@[simp] lemma equivPlace_apply (p : CMType E) (x) :
    p.equivPlace x = InfinitePlace.mk x.1 := rfl

@[simp] lemma place_equivPlace_symm (p : CMType E) (i) :
    InfinitePlace.mk (p.equivPlace.symm i).1 = i :=
  p.equivPlace.apply_symm_apply _

/-- Flip a set of infinite places. -/
def twist (p : CMType E) (S : Set (InfinitePlace E)) : CMType E where
  carrier := {x | InfinitePlace.mk x ∈ S ↔ x ∉ p}
  star_mem_iff_carrier x := by simp; tauto

lemma mem_twist (p : CMType E) (S) (x) :
    x ∈ p.twist S ↔ (InfinitePlace.mk x ∈ S ↔ x ∉ p) := Iff.rfl

@[simp] lemma twist_empty (p : CMType E) : p.twist ∅ = p := by
  ext
  simp [mem_twist]

/-- Flip one infinite place. -/
def flip (p : CMType E) (i : InfinitePlace E) : CMType E :=
  p.twist {i}

lemma mem_flip (p : CMType E) (i) (x) :
    x ∈ p.flip i ↔ (InfinitePlace.mk x = i ↔ x ∉ p) := Iff.rfl

lemma flip_rectangle (p : CMType E) {S i} (hi : i ∉ S) :
    (p.twist (insert i S)).delta + p.delta = (p.twist S).delta + (p.flip i).delta := by
  funext x
  by_cases e : InfinitePlace.mk x = i
  · simp [delta, mem_twist, mem_flip, e, hi, add_comm]
  · simp [delta, mem_twist, mem_flip, e]

lemma ext_on_type (p : CMType E) {q r : CMType E} (h : ∀ x ∈ p, x ∈ q ↔ x ∈ r) : q = r := by
  ext x
  by_cases hx : x ∈ p
  · exact h x hx
  · apply not_iff_not.mp
    simpa using h _ ((p.star_mem_iff _).mpr hx)

lemma twist_to (p q : CMType E) :
    p.twist {i | (p.equivPlace.symm i).1 ∉ q} = q := by
  apply ext_on_type p
  intro x hx
  have e : p.equivPlace.symm (InfinitePlace.mk x) = ⟨x, hx⟩ :=
    p.equivPlace.symm_apply_apply ⟨x, hx⟩
  simp [mem_twist, hx, e]

/-- Integral presentation by polarization and holomorphic rectangles.

The rectangle hypothesis only asks for relations on the face where
**all four** types contain the fixed embedding. The polarization
hypothesis recovers the opposite face. -/
lemma linearize [NumberField E] [IsTotallyComplex E] {A : Type*} [AddCommGroup A]
    (x : E →+* ℂ) (ν : CMType E → A) (T : A)
    (pol : ∀ p, ν p + ν pᶜ = T)
    (rect : ∀ p q r s, x ∈ p → x ∈ q → x ∈ r → x ∈ s →
      p.delta + q.delta = r.delta + s.delta → ν p + ν q = ν r + ν s) :
    ∃ L : ((E →+* ℂ) → ℤ) →+ A, (∀ p, L p.delta = ν p) ∧ L 1 = T := by
  obtain ⟨p, hx⟩ := exists_mem x
  let d i := ν (p.flip i) - ν p
  have formula (S : Finset (InfinitePlace E)) (hs : InfinitePlace.mk x ∉ S) :
      ν (p.twist S) = ν p + ∑ i ∈ S, d i := by
    induction S using Finset.induction with
    | empty => simp
    | @insert i S h ih =>
      obtain ⟨hn, hn'⟩ := not_or.mp (mt Finset.mem_insert.mpr hs)
      rw [Finset.sum_insert h, Finset.coe_insert]
      apply add_right_cancel (b := ν p)
      rw [rect _ _ _ _ _ hx _ _ (p.flip_rectangle (S := (S : Set _)) h), ih hn']
      · unfold d
        abel
      · simp [mem_twist, hx, hn, hn']
      · simp [mem_twist, hx, hn']
      · simp [mem_flip, hx, hn]
  -- Homogenize the affine-linear expression by the distinguished coordinate.
  let y i := (p.equivPlace.symm i).1
  let L : ((E →+* ℂ) → ℤ) →+ A := {
    toFun := fun f =>
      f x • ν p + f (star x) • (T - ν p) + ∑ i, (f x - f (y i)) • d i
    map_zero' := by simp
    map_add' := by
      intro f g
      simp only [Pi.add_apply, add_sub_add_comm, add_smul, Finset.sum_add_distrib]
      abel }
  have h1 : L 1 = T := by simp [L]
  refine ⟨L, ?_, h1⟩
  have hol (q : CMType E) (hq : x ∈ q) : L q.delta = ν q := by
    let S := Finset.univ.filter (fun i => y i ∉ q)
    have hs : InfinitePlace.mk x ∉ S := by
      have e : y (InfinitePlace.mk x) = x :=
        congrArg Subtype.val (p.equivPlace.symm_apply_apply ⟨x, hx⟩)
      simp [S, e, hq]
    have te : p.twist S = q := by simp [S, y, twist_to]
    have h := formula S hs
    rw [te] at h
    simp [L, delta_of_mem hq, h, S, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases y i ∈ q <;> simp [delta, *]
  intro q
  by_cases h : x ∈ q
  · exact hol q h
  apply add_right_cancel (b := ν qᶜ)
  rw [pol, ← hol qᶜ h, ← map_add]
  simp [h1]

/-! ## Spectral criterion -/

open Matrix
variable {n : Type*} [Fintype n]

/-- Simultaneous pure type across all conjugates. `J` should be the real
complex structure matrix on homology in rational coordinates. Zero
vectors are allowed. -/
def Pure (p : CMType E) (J : Matrix n n ℝ) (v : n → E) : Prop :=
  ∀ x : E →+* ℂ, (J.map Complex.ofReal) *ᵥ (x ∘ v) = p.weight x • (x ∘ v)

variable {p : CMType E} {J : Matrix n n ℝ} {v w : n → E}

lemma comp_ne_zero (x : E →+* ℂ) {n : Type*} {v : n → E} (hv : v ≠ 0) :
    x ∘ v ≠ 0 := by
  intro h
  apply hv
  funext i
  exact (map_eq_zero x).mp (congrFun h i)

lemma Pure.unique (h : p.Pure J v) {q} (h' : q.Pure J v) (ne : v ≠ 0) : p = q := by
  apply weight_injective
  funext x
  exact smul_left_injective ℂ (comp_ne_zero x ne) ((h x).symm.trans (h' x))

lemma Pure.pull (h : p.Pure J v) (f : E →+* F) : (p.pull f).Pure J (f ∘ v) := by
  intro x
  rw [weight_pull]
  exact h (x.comp f)

lemma Pure.conj [NumberField E] [IsCMField E] (h : p.Pure J v) :
    pᶜ.Pure J (IsCMField.complexConj E ∘ v) := by
  rw [← pull_conj]
  exact h.pull _

lemma Pure.zero (p : CMType E) (J : Matrix n n ℝ) : p.Pure J 0 := by
  intro x
  rw [show ⇑x ∘ (0 : n → E) = 0 from funext fun _ => map_zero _]
  simp

lemma Pure.add (hv : p.Pure J v) (hw : p.Pure J w) : p.Pure J (v + w) := by
  intro x
  rw [show ⇑x ∘ (v + w) = (x ∘ v) + (x ∘ w) from funext fun _ => map_add _ _ _]
  rw [mulVec_add, hv x, hw x, smul_add]

lemma Pure.smul (h : p.Pure J v) (a : E) : p.Pure J (a • v) := by
  intro x
  rw [show ⇑x ∘ (a • v) = x a • (x ∘ v) from funext fun _ => map_mul _ _ _]
  rw [mulVec_smul, h x, smul_comm]

lemma Pure.neg_structure (h : p.Pure J v) : pᶜ.Pure (-J) v := by
  intro x
  rw [show (-J).map Complex.ofReal = -(J.map Complex.ofReal) by ext; simp]
  rw [neg_mulVec, h x, weight_compl, Pi.neg_apply, neg_smul]

end CMType
end OAI.NumberTheory.Transcendence.Exponential
