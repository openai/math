module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Receiver
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Line
import Mathlib.Tactic.Linarith

/-! # Scale for binary PP tests -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


open Receiver

/-- Absolute error budget at request size n, controlling the charge paid by Ward. -/
def BudgetPP (n : ℕ) (η ρ ε : ℝ) : Prop :=
  let δ := (((n+n:ℕ):ℝ)*ε + 5*ε)
  3*(δ+ε) + δ ≤ η*ρ

lemma budget_pp (n : ℕ) {η ρ : ℝ} (e : 0 < η) (r : 0 < ρ) :
    ∃ ε > 0, BudgetPP n η ρ ε := by
  let c := 4*(((n+n:ℕ):ℝ)+5) + 3
  have p : 0 < c := by unfold c; linarith [Nat.cast_nonneg (α := ℝ) (n+n)]
  let ε := (η*ρ)/c
  have i : ε*c = η*ρ := div_mul_cancel₀ _ p.ne'
  refine ⟨ε, div_pos (mul_pos e r) p, ?_⟩
  dsimp only [BudgetPP]
  unfold c at i
  linarith only [i]

/-- Natural bound for the number of dy test rectangles & wire sizes, calibrated after p. -/
structure RoomPP (ρ B p : ℝ) (N : ℕ) : Prop where
  high : 3 ≤ N
  first (x : ℝ) : ρ ≤ x*B → 3*p ≤ (N-2:ℝ)*x
  second : 3*p ≤ N*B

lemma room_pp {ρ B : ℝ} (r : 0 < ρ) (b : 0 < B) (p : ℝ) :
    ∃ N : ℕ, RoomPP ρ B p N := by
  obtain ⟨N,h⟩ := exists_nat_gt (max 3 (max (3*p/B) (3*p/(ρ/B)+2)))
  obtain ⟨t,u,v⟩ := show _ ∧ _ ∧ _ by
    exact ⟨(max_lt_iff.mp h).1,max_lt_iff.mp (max_lt_iff.mp h).2⟩
  refine ⟨N,by exact_mod_cast t.le, ?_, (div_lt_iff₀ b |>.mp u).le⟩
  intro x e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((div_le_iff₀ b).mpr e) (by linarith))
  rw [← div_le_iff₀ (div_pos r b)]
  linarith

/-- Request property from sellout. -/
def Performs (F : Film E P h) {A} (g : Prism R (E.L.obj (A : Blend R).val))
    (n : ℕ) (η ρ : ℝ) (N k : ℕ) : Prop :=
  ρ ≤ (R.Q 0).sine R.f (R.H (E.L.obj A.val)) →
  ∀ (pos : band R (E.L.obj A.val)) (b : Spin h)
    {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D] [Flex D]
    (d : Balcony P D) {I : Type} (u : I → h.Index),
    Requests (fun i j => g.frame.on (d.realize b (u i)) (d.seat b u F A pos i j))
      g.code n η N k

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
