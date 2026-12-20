module

public import OAI.NumberTheory.RankCircuits.Spectrum.Action
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Group.Ultra

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum

/-- A complete nonarchimedean normed model of the projection laws. -/
structure Model (S : Scene) (K : Type) [NormedField K] where
  A : Type*
  [normed : NormedCommRing A]
  [complete : CompleteSpace A]
  [ultra : IsUltrametricDist A]
  [algebra : NormedAlgebra K A]
  unit : ‖(1 : A)‖ ≤ 1
  power (a : A) (n : ℕ) (hn : 0 < n) : ‖a ^ n‖ = ‖a‖ ^ n
  act : Action S K A
  contraction (F : Frame S) {U : Set F.M} (h : IsCell U) (a : A) :
    ‖act.e F U a‖ ≤ ‖a‖

attribute [instance] Model.normed Model.complete Model.ultra Model.algebra

/-- A word on alphabet α. -/
inductive Word (S : Scene) (K : Type) (α : Type)
| leaf (f : α → K)
| add : Word S K α → Word S K α → Word S K α
| mul : Word S K α → Word S K α → Word S K α
| cut (F : Frame S) (U : Set F.M) (h : IsCell U) : Word S K α → Word S K α

universe u

variable {S : Scene} {K α β γ : Type}
namespace Word

def map (x : α → β) : Word S K β → Word S K α
| .leaf f => .leaf (f ∘ x)
| .add v w => .add (v.map x) (w.map x)
| .mul v w => .mul (v.map x) (w.map x)
| .cut F U h w => .cut F U h (w.map x)

lemma map_map (x : α → β) (y : β → γ) (w : Word S K γ) :
    (w.map y).map x = w.map (y ∘ x) := by
  induction w <;> simp [map, *, Function.comp_assoc]

@[simp] lemma map_id (w : Word S K α) : w.map id = w := by
  induction w <;> simp [map, *]

/-- Leaf-wise condition. -/
def All (p : (α → K) → Prop) : Word S K α → Prop
| .leaf f => p f
| .add v w => v.All p ∧ w.All p
| .mul v w => v.All p ∧ w.All p
| .cut _ _ _ w => w.All p

lemma all_map (p) (x : α → β) (w : Word S K β) :
    (w.map x).All p ↔ w.All (fun f => p (f ∘ x)) := by
  induction w <;> simp [map, All, *]

lemma all_of_forall {p} (h : ∀ f, p f) (w : Word S K α) : w.All p := by
  induction w <;> simp [All, *]

end Word

variable [NormedField K]

/-- Realization of a symbol x : α, by idempotents in A. -/
structure Model.Symbol (M : Model S K) (α : Type) where
  val : (α → K) →ₐ[K] M.A
  bound (f) {c} (hc : 0 ≤ c) (hf : ∀ a, ‖f a‖ ≤ c) : ‖val f‖ ≤ c

namespace Model.Symbol
variable {M : Model S K} (x : M.Symbol α)

def eval (x : M.Symbol α) : Word S K α → M.A
| .leaf f => x.val f
| .add v w => x.eval v + x.eval w
| .mul v w => x.eval v * x.eval w
| .cut F U _ w => M.act.e F U (x.eval w)

def map (f : α → β) : M.Symbol β where
  val := x.val.comp (AlgHom.pi fun a => Pi.evalAlgHom _ _ (f a))
  bound g _ hc h := x.bound (g ∘ f) hc fun _ => h _

lemma val_map (f : α → β) (g) : (x.map f).val g = x.val (g ∘ f) := rfl

lemma eval_map (f : α → β) (w) : (x.map f).eval w = x.eval (w.map f) := by
  induction w <;> simp only [eval, *, Word.map, val_map]

end Model.Symbol

/-- A realizable word norm profile, the interface between physical
and algebraic tests. Models in `Type u`. -/
def Realizable (N : Word S K α → ℝ) : Prop :=
  ∃ (M : Model.{u} S K) (x : M.Symbol α), ∀ w, ‖x.eval w‖ = N w

lemma Realizable.map {N : Word S K α → ℝ} (h : Realizable.{u} N) (f : α → β) :
    Realizable.{u} (N ∘ Word.map f) := by
  obtain ⟨M,x,h⟩ := h
  exact ⟨M,x.map f,fun w => by rw [Model.Symbol.eval_map, h, Function.comp_apply]⟩

/-- Word compactness property used for taking outer limits. -/
def ModelCompact (S : Scene) (K : Type) [NormedField K] : Prop :=
  ∀ (α : Type) [Finite α],
    IsCompact {N : Word S K α → ℝ | Realizable.{1} N}

end OAI.NumberTheory.RankCircuits.Spectrum
