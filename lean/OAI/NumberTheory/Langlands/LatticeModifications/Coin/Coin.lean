module

public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.Algebra.Algebra.Rat

public import OAI.NumberTheory.Langlands.AG.Limits
public import OAI.NumberTheory.Langlands.AG.BivCore
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Compact cycles with coefficients, modulo translations

On non-quasi-compact marked spaces we use cycles on proper test supports.
We impose pushforward relations before forming coinvariants with coefficients.
-/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space

universe u
variable {k : Type} [CommRing k] [BM (Space k)] {X : Space k} {G : Type}
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
variable (σ : G → (X ⟶ X)) (ρ : G → Module.End ℂ W)

namespace Coin

structure Index (X : Space k) where
  T : Space k
  h : BProper T.toPt
  f : T ⟶ X
  x : CH T

def gen {T : Space k} (h : BProper T.toPt) (f : T ⟶ X) (x : CH T) :
    W →ₗ[ℂ] (Index X →₀ W) :=
  Finsupp.lsingle ⟨T, h, f, x⟩

inductive Rel : (Index X →₀ W) → Prop where
| add {T} (f : T ⟶ X) h x y w :
    Rel (gen h f (x + y) w - (gen h f x w + gen h f y w))
| push {T U} (u : T ⟶ U) (hu : BProper u) (f : U ⟶ X) h₁ h₂ x w :
    Rel (gen h₂ f (push u x) w - gen h₁ (u ≫ f) x w)
| act {T} (f : T ⟶ X) (g : G) h x w :
    Rel (gen h (f ≫ σ g) x (ρ g w) - gen h f x w)

def relations : Submodule ℂ (Index X →₀ W) :=
  Submodule.span ℂ {x | Rel σ ρ x}

end Coin

public def Coin : Type (max 1 u) := (Coin.Index X →₀ W) ⧸ Coin.relations σ ρ

namespace Coin

@[no_expose] public instance : AddCommGroup (Coin σ ρ) := by delta Coin; infer_instance
@[no_expose] public instance : Module ℂ (Coin σ ρ) := Submodule.Quotient.module _
@[no_expose] public instance : Module ℚ (Coin σ ρ) := Module.compHom _ (algebraMap ℚ ℂ)

variable {T U : Space k}

def q : (Index X →₀ W) →ₗ[ℂ] Coin σ ρ := (relations σ ρ).mkQ

def of' (h : BProper T.toPt) (f : T ⟶ X) (x : CH T) : W →ₗ[ℂ] Coin σ ρ :=
  q σ ρ ∘ₗ gen h f x

lemma eqn {a b : Index X →₀ W} (h : Rel σ ρ (a-b)) : q σ ρ a = q σ ρ b :=
  (Submodule.Quotient.eq (relations σ ρ)).mpr (Submodule.subset_span h)

lemma add (h : BProper T.toPt) (f : T ⟶ X) (x y : CH T) :
    of' σ ρ h f (x + y) = of' σ ρ h f x + of' σ ρ h f y := by
  ext w
  simp only [of', LinearMap.comp_apply, LinearMap.add_apply, ← map_add]
  exact eqn σ ρ (.add f h x y w)

public def of (h : BProper T.toPt) (f : T ⟶ X) : CH T →ₗ[ℚ] W →ₗ[ℂ] Coin σ ρ :=
  (AddMonoidHom.mk' _ (add σ ρ h f)).toRatLinearMap

public lemma push {u : T ⟶ U} (hu : BProper u) (f : U ⟶ X) (h₁ h₂) (x : CH T) :
    of σ ρ h₂ f (push u x) = of σ ρ h₁ (u ≫ f) x := by
  ext w
  exact eqn σ ρ (.push _ hu f h₁ h₂ x w)

public lemma act (f : T ⟶ X) (g : G) (h) (x : CH T) (w : W) :
    of σ ρ h (f ≫ σ g) x (ρ g w) = of σ ρ h f x w :=
  eqn σ ρ (.act f g h x w)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

public lemma ext {g g' : Coin σ ρ →ₗ[ℂ] M}
    (h : ∀ (T) (ht) (f : T ⟶ X) (x : CH T) (w : W), g (of σ ρ ht f x w) = g' (of σ ρ ht f x w)) :
    g = g' := by
  have H : g ∘ₗ q σ ρ = g' ∘ₗ q σ ρ := by
    ext ⟨T, ht, f, x⟩ w
    exact h T ht f x w
  ext v
  obtain ⟨z, rfl⟩ := (show Function.Surjective (q σ ρ) from Submodule.mkQ_surjective _) v
  exact LinearMap.congr_fun H z

public structure Family (M : Type*) [AddCommGroup M] [Module ℂ M] where
  app : ∀ {T}, BProper (Space.toPt T) → (T ⟶ X) → CH T →+ (W →ₗ[ℂ] M)
  push : ∀ {T U} {u : T ⟶ U}, BProper u → ∀ (f : U ⟶ X) (h₁ h₂) (x : CH T),
      app h₂ f (BM.push u x) = app h₁ (u ≫ f) x
  act : ∀ {T} (f : T ⟶ X) (g : G) h (x : CH T) (w : W),
      app h (f ≫ σ g) x (ρ g w) = app h f x w

namespace Family

variable {σ ρ} (F : Family σ ρ M)

def free : (Index X →₀ W) →ₗ[ℂ] M :=
  Finsupp.lsum ℂ fun i => F.app i.h i.f i.x

lemma free_gen (h) (f : T ⟶ X) (x : CH T) (w : W) :
    F.free (gen h f x w) = F.app h f x w := by simp [free, gen]

public def lift : Coin σ ρ →ₗ[ℂ] M :=
  (relations σ ρ).liftQ F.free (by
    rw [relations, Submodule.span_le]
    intro _ h
    cases h
    all_goals simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, free_gen,
                         LinearMap.add_apply, sub_eq_zero]
    · exact LinearMap.congr_fun (F.push ‹_› ..) _
    · exact F.act ..)

@[simp] public lemma lift_of (h) (f : T ⟶ X) (x : CH T) (w : W) :
    F.lift (of σ ρ h f x w) = F.app h f x w := F.free_gen h f x w

end Family

public def grade (i : ℤ) : Submodule ℂ (Coin σ ρ) :=
  Submodule.span ℂ {y | ∃ T h, ∃ f : T ⟶ X, ∃ x w, x ∈ BM.grade T i ∧ of σ ρ h f x w = y}

public lemma grade_le {i : ℤ} {s : Submodule ℂ (Coin σ ρ)} :
    grade σ ρ i ≤ s ↔
    ∀ (T) (h) (f : T ⟶ X) (x : CH T) (w : W), x ∈ BM.grade T i → of σ ρ h f x w ∈ s := by
  rw [grade, Submodule.span_le]
  constructor
  · exact fun H T h f x w e => H ⟨T, h, f, x, w, e, rfl⟩
  · rintro H _ ⟨T, h, f, x, w, e, rfl⟩
    exact H T h f x w e

public lemma mem_grade {i : ℤ} (h) (f : T ⟶ X) {x : CH T} (e : x ∈ BM.grade T i) (w : W) :
    of σ ρ h f x w ∈ grade σ ρ i :=
  (grade_le σ ρ).mp le_rfl _ _ _ _ _ e

end Coin
end OAI.NumberTheory.Langlands.LatticeModifications

