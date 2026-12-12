module

public import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Tate
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.TensorPair

public import Mathlib.LinearAlgebra.Contraction

/-! # The diagonal class on a smooth proper variety -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TensorProduct
variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [AddCommMonoid B]
  [Module R A] [Module R B]

def sliceL : A ⊗[R] B →ₗ[R] Module.Dual R A →ₗ[R] B :=
  dualTensorHom R _ B ∘ₗ (Module.Dual.eval R A).rTensor B

@[simp] lemma sliceL_tmul (x : A) (y : B) (f : Module.Dual R A) :
    sliceL (x ⊗ₜ[R] y) f = f x • y := rfl

def IsPerfect (t : A ⊗[R] B) : Prop := Function.Bijective (sliceL t)

end TensorProduct

namespace AlgebraicGeometry.SFT

open CartesianMonoidalCategory

variable {S : Scheme} (X : SFT S)

/-- Diagonal. -/
def diag : X ⟶ X ⊗ X := lift (𝟙 X) (𝟙 X)

lemma diag_fst : X.diag ≫ CartesianMonoidalCategory.fst X X = 𝟙 X := lift_fst ..
lemma diag_snd : X.diag ≫ CartesianMonoidalCategory.snd X X = 𝟙 X := lift_snd ..

lemma diag_braiding : X.diag ≫ (β_ X X).hom = X.diag := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, braiding_hom_fst, diag_fst, diag_snd]
  · rw [Category.assoc, braiding_hom_snd, diag_fst, diag_snd]

instance : IsClosedImmersion X.diag.hom := by
  have : IsClosedImmersion (X.diag.hom ≫ (CartesianMonoidalCategory.fst X X).hom) := by
    rw [← comp_hom, diag_fst, id_hom]; infer_instance
  exact IsClosedImmersion.of_comp _ (CartesianMonoidalCategory.fst X X).hom

variable [IsLocallyNoetherian S]

abbrev diagOff : X.diag.off ⟶ X ⊗ X := X.diag.offImm

lemma range_diagOff : Set.range X.diagOff.hom = (Set.range X.diag.hom)ᶜ :=
  X.diag.truePair_offImm.range

variable {X} {A B : SFT S}

def toDiagOff (a : A ⟶ X ⊗ X) (h : ∀ x y, X.diag.hom x ≠ a.hom y) :
    A ⟶ X.diag.off :=
  a.openLift _ (by
    intro y _
    have he : a.hom y ∈ Set.range X.diagOff.hom := by
      rw [range_diagOff]
      rintro ⟨x, hx⟩
      exact h x y hx
    rw [diagOff, Hom.offImm, openImm_hom, Scheme.Opens.range_ι] at he
    exact he)

lemma toDiagOff_diagOff (a : A ⟶ X ⊗ X) (h) :
    toDiagOff a h ≫ X.diagOff = a :=
  Hom.openLift_imm ..

def diagOffSwap (X : SFT S) : X.diag.off ⟶ X.diag.off :=
  toDiagOff (X.diagOff ≫ (β_ X X).hom) (by
    intro x y e
    have f := congrArg (β_ X X).hom.hom e
    rw [← Scheme.Hom.comp_apply, ← comp_hom, diag_braiding, ← Scheme.Hom.comp_apply,
      ← comp_hom, Category.assoc, SymmetricCategory.symmetry, Category.comp_id] at f
    have hy : X.diagOff.hom y ∈ Set.range X.diagOff.hom := Set.mem_range_self _
    rw [range_diagOff] at hy
    exact hy ⟨x,f⟩)

lemma diagOffSwap_diagOff (X : SFT S) :
    X.diagOffSwap ≫ X.diagOff = X.diagOff ≫ (β_ X X).hom :=
  toDiagOff_diagOff ..

def diagCross (a : A ⟶ X) (b : B ⟶ X) (h : Disjoint (Set.range a.hom) (Set.range b.hom)) :
    A ⊗ B ⟶ X.diag.off :=
  toDiagOff (a ⊗ₘ b) (by
    intro x y e
    refine Set.disjoint_left.mp h (show x ∈ _ from ?_) ?_
    · have f := congrArg (CartesianMonoidalCategory.fst X X).hom e
      rw [← Scheme.Hom.comp_apply, ← comp_hom, diag_fst, ← Scheme.Hom.comp_apply, ← comp_hom,
        tensorHom_fst, comp_hom, Scheme.Hom.comp_apply] at f
      exact ⟨_, f.symm⟩
    · have f := congrArg (CartesianMonoidalCategory.snd X X).hom e
      rw [← Scheme.Hom.comp_apply, ← comp_hom, diag_snd, ← Scheme.Hom.comp_apply, ← comp_hom,
        tensorHom_snd, comp_hom, Scheme.Hom.comp_apply] at f
      exact ⟨_, f.symm⟩)

lemma diagCross_diagOff (a : A ⟶ X) (b : B ⟶ X) (h) :
    diagCross a b h ≫ X.diagOff = a ⊗ₘ b :=
  toDiagOff_diagOff ..

omit [IsLocallyNoetherian S] in
lemma TruePair.disjoint_range {i : B ⟶ X} {j : A ⟶ X} (h : TruePair i j) :
    Disjoint (Set.range j.hom) (Set.range i.hom) := by rw [h.range]; exact disjoint_compl_left

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Cell

open SFT

section Diagonal
variable {S : Scheme.{0}} [IsLocallyNoetherian S] (X : SFT S)

def diagSwap : pair X.diagOff ⟶ pair X.diagOff :=
  pairMap _ _ _ _ X.diagOffSwap_diagOff

def diagAbs : single X ⊗ single X ⟶ pair X.diagOff :=
  (tensorSingleIso (MonoidalCategory.tensor _) X X).hom ≫ inCone (singleMap X.diagOff)

def diagRel {X D U : SFT S} {i : D ⟶ X} {j : U ⟶ X} (h : TruePair i j) :
    single U ⊗ pair i ⟶ pair X.diagOff :=
  (tensorSinglePairIso (MonoidalCategory.tensor _) U i).hom ≫
    pairMap (𝟙 U ⊗ₘ i) _ (diagCross j i h.disjoint_range) (j ⊗ₘ 𝟙 X)
      (by rw [diagCross_diagOff, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id])

end Diagonal

variable {S : Scheme.{0}} {s : S.pt ℂ}
  {D A B : Cell (SFT S)} {n i j : ℤ}

/-- Künneth component of a class on `D` pulled back to `A ⊗ B`. -/
def kunPull [KunB] (θ : D.HB s ℚ n) (f : A ⊗ B ⟶ D) (h : i+j=n) :
    A.HB s ℚ i ⊗[ℚ] B.HB s ℚ j :=
  kunπB s ℚ A B h (pullB s ℚ n f θ)

/-- Properties of the diagonal class. -/
structure IsDiagonal [KunB] {K : Type} [Field K] {s : K →+* ℂ}
    {X : SchFT K} {d : ℕ} (θ : (pair X.diagOff).HB (Sp.pt s) ℚ (2*d)) : Prop where
  swap : pullB (Sp.pt s) ℚ (2*d) (diagSwap X) θ = θ
  act (g : BaseGauge s) :
    g.act (pair X.diagOff) (2*d) (1 ⊗ₜ[ℚ] θ) = g.chi^d • (1 ⊗ₜ[ℚ] θ)
  abs {i j : ℤ} (h : i+j=2*d) :
    TensorProduct.IsPerfect (kunPull θ (diagAbs X) h)
  rel {D U : SchFT K} {f : D ⟶ X} {a : U ⟶ X} (p : TruePair f a) {i j : ℤ} (h : i+j=2*d) :
    TensorProduct.IsPerfect (kunPull θ (diagRel p) h)

class DiagPerfect : Prop where
  exists_isDiagonal [KunB] {K : Type} [Field K] (s : K →+* ℂ) (X : SchFT K)
    [Smooth X.π] [IsProper X.π] (d : ℕ) (dim : ∀ x, X.π.rdim x = d) :
    ∃ θ : (pair X.diagOff).HB (Sp.pt s) ℚ (2*d),
      IsDiagonal (s := s) (X := X) (d := d) θ

end OAI.NumberTheory.Transcendence.Cell
