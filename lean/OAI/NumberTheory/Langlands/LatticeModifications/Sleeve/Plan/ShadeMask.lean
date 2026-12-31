module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Preview
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Estimates at a dead mask are reduced to those at a live one
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {s : PIT.Station I} {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]

namespace Plan

/-- Dead total earnings through every sticker at this location. -/
structure Dead (p : Plan s v Z) (i : ℕ) (z : Z) (a : Bool) (x : Qty) (u : ℚ) : Prop where
  quote : p.xi a x u z = 0
  empty {A m E c} : Slot s A m x E c →
    len _ (p.total i z x (.word A E)).obj = 0

omit [Serre.Available.{0}] in
private lemma defect_le {C : Ac} [Abel C] [Measured C] {X : C} (S T : Sb X) :
    len _ (S.defect T) ≤ len _ X :=
  ((len _).sb_push_le T.proj S).trans ((len _).sb_le S)

variable {p : Plan s v Z} {i : ℕ} {z z' : Z} {a : Bool}

section
variable {A : I → Tokens} {m : I → Marker} {x : Qty} {u : ℚ} {E : Battery M} {c q : ℝ}

lemma via_predicts (e : z = z' ∨ p.Dead i z a x u)
    (h : Slot s A m x E c)
    (k : |(len _).sb (p.spot i z' a x u (.word A E)) - c * p.xi a x u z'| ≤ q) :
    |(len _).sb (p.spot i z a x u (.word A E)) - c * p.xi a x u z| ≤ q := by
  rcases e with rfl | e
  · exact k
  rw [e.quote,mul_zero,sub_zero,abs_of_nonneg ((len _).sb_nonneg _)]
  exact ((len _).sb_le _).trans ((e.empty h).le.trans ((abs_nonneg _).trans k))

lemma Dead.carries (e : p.Dead i z a x u) (h : Slot s A m x E c)
    (u' : ℚ) (k : 0 ≤ q) :
    len _ ((p.spot i z a x u (.word A E)).defect (p.spot i z (!a) x u' (.word A E))) ≤ q :=
  (defect_le _ _).trans ((e.empty h).le.trans k)
end

lemma via_mask {n : ℕ} {x : Vtx n → Qty} {u : Vtx n → ℚ}
    (e : ∀ t, z = z' ∨ p.Dead i z a (x t) (u t))
    {Y : Fin n → I → Tokens} {G : Battery M} {f : ∀ j, StepOp (Y j) G} {A m E c}
    (h : Packed s f A m x E c)
    {q : ℝ} (g : p.Previewed i z' a x u (strideBox f A E) q) :
    p.Previewed i z a x u (strideBox f A E) q := by
  by_cases eq : z = z'
  · rwa [eq]
  have k t : len _ (p.total i z (x t) ((strideBox f A E).obj t)).obj = 0 :=
    ((e t).resolve_left eq).empty (h.slot t)
  have nn : 0 ≤ q := ((len _).nonneg _).trans (g.small 0)
  refine ⟨g.epic_edge, fun _ t _ => (defect_le _ _).trans ((k t).le.trans nn), fun j => ?_⟩
  unfold Cube.gap
  apply (defect_le _ _).trans
  simpa only [(len _).apply_bipro,k,Finset.sum_const_zero] using nn
