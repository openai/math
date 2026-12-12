module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Small supports for affine schemes

A set has the `Low` property through dimension `n` if every tuple of
more than `n` global functions satisfies an integral polynomial relation
on it. Applied to affine schemes over an algebraic number field, this
records a dimension bound on Zariski closures in a way that will interact
directly with global de Rham forms. The basic properties here work over ℤ.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

/-- Any tuple of global functions of length greater than `n` satisfies
a nontrivial integral polynomial relation on `s`. -/
def Low (X : Scheme.{u}) (s : Set X) (n : ℤ) : Prop :=
  ∀ m : ℕ, n < m → ∀ x : Fin m → Γ(X, ⊤), ∃ P : MvPolynomial (Fin m) ℤ,
    P ≠ 0 ∧ ∀ y ∈ s, y ∉ X.basicOpen (MvPolynomial.aeval x P)

variable {X Y : Scheme.{u}} {s t : Set X} {n n' : ℤ}

lemma Low.empty : X.Low ∅ n :=
  fun _ _ _ => ⟨1, one_ne_zero, fun _ h => h.elim⟩

lemma Low.subset (h : X.Low s n) (ht : t ⊆ s) : X.Low t n := by
  intro m hm x
  obtain ⟨p, hp, H⟩ := h m hm x
  exact ⟨p, hp, fun y hy => H y (ht hy)⟩

lemma Low.mono (h : X.Low s n) (hn : n ≤ n') : X.Low s n' :=
  fun m hm => h m (hn.trans_lt hm)

lemma Low.union (hs : X.Low s n) (ht : X.Low t n) : X.Low (s ∪ t) n := by
  intro m hm x
  obtain ⟨p, hp, H⟩ := hs m hm x
  obtain ⟨q, hq, K⟩ := ht m hm x
  refine ⟨p*q, mul_ne_zero hp hq, ?_⟩
  rw [map_mul, basicOpen_mul]
  rintro y (hy|hy) ⟨h₁,h₂⟩
  · exact H y hy h₁
  · exact K y hy h₂

lemma Low.biUnion {ι : Type*} {I : Set ι} (hi : I.Finite) {s : ι → Set X}
    (hs : ∀ i ∈ I, X.Low (s i) n) : X.Low (⋃ i ∈ I, s i) n := by
  induction I, hi using Set.Finite.induction_on with
  | empty => simpa using (empty (X := X) (n := n))
  | @insert i I _ _ ih =>
    rw [Set.biUnion_insert]
    exact (hs i (Set.mem_insert ..)).union (ih fun j hj => hs j (Set.mem_insert_of_mem _ hj))

lemma Low.iUnion {ι : Type*} [Finite ι] {s : ι → Set X}
    (hs : ∀ i, X.Low (s i) n) : X.Low (⋃ i, s i) n := by
  simpa using biUnion (Set.toFinite Set.univ) (fun i _ => hs i)

lemma Low.closure (h : X.Low s n) : X.Low (closure s) n := by
  intro m hm x
  obtain ⟨p, hp, H⟩ := h m hm x
  exact ⟨p, hp, fun _ hy => closure_minimal (fun _ => H _) (X.basicOpen _).isOpen.isClosed_compl hy⟩

lemma Hom.preimage_basicOpen_aeval (f : X ⟶ Y) {ι : Type*}
    (x : ι → Γ(Y, ⊤)) (p : MvPolynomial ι ℤ) :
    f ⁻¹ᵁ Y.basicOpen (MvPolynomial.aeval x p) =
    X.basicOpen (MvPolynomial.aeval (f.appTop ∘ x) p) := by
  rw [preimage_basicOpen_top]
  exact congrArg X.basicOpen
    (MvPolynomial.comp_aeval_apply x (f.appTop.hom.toIntAlgHom) p)

lemma Low.image (h : X.Low s n) (f : X ⟶ Y) : Y.Low (f '' s) n := by
  intro m hm x
  obtain ⟨p, hp, H⟩ := h m hm (f.appTop ∘ x)
  rw [← f.preimage_basicOpen_aeval] at H
  refine ⟨p, hp, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact H y hy

lemma Low.relation (h : X.Low s n) [IsReduced Y] (f : Y ⟶ X)
    (hf : ∀ y, f y ∈ s) {m : ℕ} (hm : n < m) (x : Fin m → Γ(X, ⊤)) :
    ∃ p : MvPolynomial (Fin m) ℤ, p ≠ 0 ∧ MvPolynomial.aeval (f.appTop ∘ x) p = 0 := by
  obtain ⟨p, hp, H⟩ := h m hm x
  refine ⟨p, hp, eq_zero_of_basicOpen_eq_bot _ ?_⟩
  rw [← f.preimage_basicOpen_aeval]
  exact le_bot_iff.mp fun y hy => (H _ (hf y) hy).elim

end AlgebraicGeometry.Scheme
