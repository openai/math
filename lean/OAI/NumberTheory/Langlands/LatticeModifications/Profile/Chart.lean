module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Cast

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

set_option autoImplicit false

open Mosaic Module

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

structure Chart (P : Profile n E) (a : Mosaic P.word) (R : Type) [CommRing R] where
  levels : a.Levels
  I : Type
  fin : Finite I
  poly : P.Pose a (MvPolynomial I R)

attribute [instance] Chart.fin

namespace Chart
variable (s : P.Chart a R)

def pose (f : R →+* A) (x : s.I → A) : P.Pose a A :=
  Pose.map (MvPolynomial.eval₂Hom f x) s.poly

lemma map_pose (f : R →+* A) (g : A →+* B) (x : s.I → A) :
    Pose.map g (s.pose f x) = s.pose (g.comp f) (g ∘ x) := by
  have e : g.comp (MvPolynomial.eval₂Hom f x) =
      MvPolynomial.eval₂Hom (g.comp f) (g ∘ x) := by
    apply MvPolynomial.ringHom_ext <;> simp
  rw [pose, ← Pose.map_comp, e, pose]

def troupe (f : R →+* A) : Set (P.Cast a A) :=
  Set.range (fun x => Pose.cast s.levels (s.pose f x))

def Proper : Prop :=
  ∀ {A K : Type} [CommRing A] [Field K] [IsDomain A] [ValuationRing A]
    [Algebra A K] [IsFractionRing A K] (f : R →+* A),
    s.troupe ((algebraMap A K).comp f) ⊆ Cast.map (algebraMap A K) '' s.troupe f

def Full : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] (f : R →+* A), s.troupe f = Set.univ

lemma troupe_image (f : R →+* A) (g : A →+* B) :
    Cast.map g '' s.troupe f ⊆ s.troupe (g.comp f) := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨g ∘ x, by rw [Pose.map_cast, map_pose]⟩

lemma troupe_image_of_surjective (f : R →+* A) {g : A →+* B}
    (hg : Function.Surjective g) :
    Cast.map g '' s.troupe f = s.troupe (g.comp f) := by
  apply Set.Subset.antisymm (s.troupe_image f g)
  rintro _ ⟨x, rfl⟩
  choose y hy using fun i => hg (x i)
  refine ⟨_, ⟨y, rfl⟩, ?_⟩
  rw [Pose.map_cast, map_pose, show g ∘ y = x from funext hy]

lemma slide_mem_troupe (f : R →+* A) (p : P.Pose a A) (x : P.Cast a A) :
    Cast.slide p⁻¹ x ∈ s.troupe f ↔ ∃ y, Pose.cast s.levels (p * s.pose f y) = x := by
  constructor
  · rintro ⟨y, hy⟩
    dsimp only at hy
    exact ⟨y, by rw [Pose.cast_mul, hy, ← Cast.slide_mul, mul_inv_cancel, Cast.slide_one]⟩
  · rintro ⟨y, rfl⟩; exact ⟨y, by rw [← Pose.cast_mul, inv_mul_cancel_left]⟩

end Chart
end OAI.NumberTheory.Langlands.LatticeModifications.Profile
