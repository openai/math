module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Marking
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Phi.SquareLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Match

/-!
# Ticket for producing a local approximation
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
open Pairing
variable {n : ℕ} {K : Kit B.k} {b : Bunch K.G.Z n} {J P : Type}
open Forms Trop

namespace Desk

variable [Points B.k]
variable (d : Desk L ι J K b P) (m : Marking K b)
variable (ℓ : L.H.TorsionLength)
@[expose] public section

/-- A certificate for an alignment approximation: two systems representing the target
tensor approximately; a commuting unit with the prescribed order bounds on both sides;
and small discrepancy between lattice displacements. -/
def Ticket (t : K.T n) (p q : P) (δ ε : ℝ) : Prop :=
  ∃ (X : L.Spool) (C : CommAlgCat.{0} B.k) (ρ : ι → C →ₐ[B.k] X.End)
    (u : (Op J X)ˣ) (U V : Trop.System B.k C) (r : ℝ),
    X.Pos ∧ d.back.Paints X ρ ∧
    d.m.Lower u.val p ∧ d.m.Lower (u⁻¹).val q ∧
    (∀ c, Commute u.val (d.cut X fun i => ρ i c)) ∧
    (∀ f a, d.Realizes X ρ f a → ∃ x,
      dist (m.mark x) (m.goal t) ≤ δ ∧
      Phi.LiftOf (K.total b) x (Trop.map a (U.term - V.term))) ∧
    ∀ j, ℓ.Match X.h.form (ρ (d.pick j)) U V (KEnd.iso (unitAt u j))
      (r * d.weight j) (ε * d.weight j)

lemma ticket_zero {X : L.Spool} (hx : X.Pos) (u : (Op J X)ˣ) {p q : P}
    (hp : d.m.Lower u.val p) (hq : d.m.Lower (u⁻¹).val q)
    {r ε} (h : ∀ j, ∃ M, ℓ.Within M X.h.form (.refl _) (r * d.weight j) ∧
      ℓ.Within M M (KEnd.iso (unitAt u j)) (ε * d.weight j)) :
    d.Ticket m ℓ 0 p q 0 ε := by
  refine ⟨X, .of _ B.k, fun _ => Algebra.ofId _ _, u, 1, 1, r, hx,
    (fun c => (d.back.alg X).algebraMap_mem c), hp, hq,
    (fun c => (Algebra.commutes (c : B.k) u.val).symm), ?_, ?_⟩
  · intro f a _
    exact ⟨0, by simp, by rw [sub_self, map_zero]; exact .zero⟩
  · intro j
    obtain ⟨M, hM, hε⟩ := h j
    exact .one hM hε

end
end Desk
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
