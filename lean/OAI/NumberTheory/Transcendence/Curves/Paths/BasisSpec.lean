module

public import OAI.NumberTheory.Transcendence.Curves.Paths.PathBasis
public import OAI.NumberTheory.Transcendence.Curves.ComparisonSpec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv

/-!
# Path basis existence specification for smooth affine curves

Also coordinates on additive characters.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

/-- Connected smooth affine curves have finite free path bases. -/
class FreeCurve : Prop where
  exists_basis {k : Type} (A : Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (ι : k →+* ℂ) [ConnectedSpace (Sol ι A)] :
    ∃ α : Type, Finite α ∧ Nonempty (PathBasis (Sol ι A) α)

section
variable {C : Type*} [TopologicalSpace C]

/-- An additive character as a multiplicative homomorphism. -/
def LoopChar.hom {x : C} (f : LoopChar x) :
    FundamentalGroup C x →* Multiplicative ℂ where
  toFun p := Multiplicative.ofAdd (f p)
  map_one' := congrArg Multiplicative.ofAdd f.refl
  map_mul' p q := congrArg Multiplicative.ofAdd ((f.trans q p).trans (add_comm ..))

namespace PathBasis
variable {α : Type*} (b : PathBasis C α)

theorem char_ext {x : C} {f g : LoopChar x}
    (h : ∀ i, f (b.gen x i) = g (b.gen x i)) : f = g := by
  have he : f.hom = g.hom := b.hom_ext (fun i => congrArg Multiplicative.ofAdd (h i))
  exact LoopChar.ext fun p => congrArg Multiplicative.toAdd (DFunLike.congr_fun he p)

/-- Additive characters are determined freely on the basis loops. -/
def equivLoopChar (x : C) : LoopChar x ≃ₗ[ℂ] (α → ℂ) where
  toFun f i := f (b.gen x i)
  invFun u :=
    LoopChar.mk
      (fun p => (FreeGroup.lift (fun i => Multiplicative.ofAdd (u i))
        (b.equiv p)).toAdd)
      (by simp [add_comm])
  left_inv f := b.char_ext (by simp)
  right_inv u := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem equivLoopChar_apply (x : C) (f : LoopChar x) (i : α) :
    b.equivLoopChar x f i = f (b.gen x i) := rfl

@[simp] theorem equivLoopChar_symm_gen (x : C) (u : α → ℂ) (i : α) :
    (b.equivLoopChar x).symm u (b.gen x i) = u i :=
  congrFun ((b.equivLoopChar x).apply_symm_apply u) i

include b in
theorem finite_loopChar [Finite α] (x : C) : Module.Finite ℂ (LoopChar x) :=
  Module.Finite.equiv (b.equivLoopChar x).symm

include b in
theorem finrank_loopChar [Finite α] (x : C) :
    Module.finrank ℂ (LoopChar x) = Nat.card α := by
  let := Fintype.ofFinite α
  rw [(b.equivLoopChar x).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

/-- The rank of a free group is independent of basis. -/
def indexEquiv {β : Type*} [Nonempty C] (b' : PathBasis C β) : α ≃ β :=
  let x := Classical.ofNonempty (α := C)
  Equiv.ofFreeGroupEquiv ((b.loops x).symm.trans (b'.loops x))

end PathBasis
end

/-- A more precise specification in the case of finite covers of punctured lines.
For nonempty connected spaces the degree is positive. -/
class FreeCover : Prop where
  basis_card {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)
      [ConnectedSpace (A.Pt ι)] :
    ∃ β : Type, Finite β ∧ Nonempty (PathBasis (A.Pt ι) β) ∧
      0 < A.deg ∧ Nat.card β + A.deg = 1 + A.deg * (L.poles ι).card

namespace PathBasis

section
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : k →+* ℂ}
  [ConnectedSpace (A.Pt ι)] [FreeCover] {α : Type*} (b : PathBasis (A.Pt ι) α)
include b

theorem card_cover :
    Nat.card α + A.deg = 1 + A.deg * (L.poles ι).card := by
  obtain ⟨β, _, ⟨b'⟩, _, he⟩ := FreeCover.basis_card A ι
  rwa [Nat.card_congr (b.indexEquiv b')]

theorem card_poles_le : (L.poles ι).card ≤ Nat.card α := by
  obtain ⟨β,_,_,hd,_⟩ := FreeCover.basis_card A ι
  have he := b.card_cover
  cases hc : (L.poles ι).card with
  | zero => exact Nat.zero_le _
  | succ c =>
    rw [hc, Nat.mul_succ] at he
    have : c ≤ A.deg * c := Nat.le_mul_of_pos_left _ hd
    omega

end

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι : k →+* ℂ} [ConnectedSpace (Sol ι A)] {α β : Type*}
    (b : PathBasis (Sol ι A) α)

include b in
theorem finite_index [FreeCurve] : Finite α := by
  obtain ⟨β, _, ⟨b'⟩⟩ := FreeCurve.exists_basis A ι
  exact Finite.of_equiv β (b.indexEquiv b').symm

variable [Perfect]

include b in
theorem finrank_hdR [Finite α] :
    Module.finrank k (HdR k A) = Nat.card α := by
  let := ι.toAlgebra
  obtain ⟨x⟩ := (inferInstance : Nonempty (Sol ι A))
  obtain ⟨e,_⟩ := Perfect.equiv_exists x
  calc
    _ = Module.finrank ℂ (LoopChar x) :=
      (Module.finrank_baseChange (R := ℂ)).symm.trans e.finrank_eq
    _ = _ := b.finrank_loopChar x

include b in
theorem indices_equiv [Finite α] (c : Module.Basis β k (HdR k A)) : Nonempty (α ≃ β) := by
  let := ι.toAlgebra
  obtain ⟨x⟩ := (inferInstance : Nonempty (Sol ι A))
  obtain ⟨e,_⟩ := Perfect.equiv_exists x
  exact ⟨(Module.Basis.ofEquivFun (b.equivLoopChar x)).indexEquiv ((c.baseChange ℂ).map e)⟩

variable [FreeCurve]
variable (ι)

/-- Given a basis for de Rham, one can use the same index type on the Betti side. -/
theorem nonempty_of_basis (c : Module.Basis α k (HdR k A)) :
    Nonempty (PathBasis (Sol ι A) α) := by
  obtain ⟨β, _, ⟨b'⟩⟩ := FreeCurve.exists_basis A ι
  obtain ⟨e⟩ := b'.indices_equiv c
  exact ⟨b'.reindex e⟩

include ι in
theorem finite_hdR : Module.Finite k (HdR k A) := by
  let c := Module.Free.chooseBasis k (HdR k A)
  obtain ⟨b'⟩ := nonempty_of_basis ι c
  have := b'.finite_index
  exact Module.Finite.of_basis c

theorem nonempty_finrank :
    Nonempty (PathBasis (Sol ι A) (Fin (Module.finrank k (HdR k A)))) := by
  have := finite_hdR (A := A) ι
  exact nonempty_of_basis ι (Module.finBasis ..)

end PathBasis

theorem FreeCover.loopChar [FreeCover] {k : Type} [Field k] {L : Line k}
    (A : Cover L) (ι : k →+* ℂ) [ConnectedSpace (A.Pt ι)] (x : A.Pt ι) :
    Module.Finite ℂ (LoopChar x) ∧
      Module.finrank ℂ (LoopChar x) + A.deg = 1 + A.deg * (L.poles ι).card := by
  obtain ⟨α, _, ⟨b⟩, _, he⟩ := FreeCover.basis_card A ι
  exact ⟨b.finite_loopChar x, by rwa [b.finrank_loopChar x]⟩

/-- The conjugacy class of a small positive circle. -/
def PositiveAround {s : Set ℂ} (a : ℂ) {x : s} (γ : πpath x x) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (u : ℂ) (y : s) (p : πpath x y) (q : Path y y),
    u ≠ 0 ∧ ‖u‖ < ε ∧
    (∀ t, (q t : ℂ) = a + u * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))) ∧
    γ = (p.trans (.mk q)).trans p.symm

/-- Path basis for punctured lines with standard local monodromy. -/
class FreeLine : Prop where
  positive {α : Type} [Finite α] (s : Set ℂ) (p : α ↪ ℂ)
    (hs : s = (Set.range p)ᶜ) :
    ∃ b : PathBasis s α, ∀ (x : s) (i : α), PositiveAround (p i) (b.gen x i)

theorem FreeLine.basis_U [FreeLine] (S : Finset ℂ) :
    Nonempty (PathBasis (U S) S) := by
  obtain ⟨b,_⟩ := FreeLine.positive (U S) (Function.Embedding.subtype fun x => x ∈ S)
    (by simp [U])
  exact ⟨b⟩

end OAI.NumberTheory.Transcendence.Curves
