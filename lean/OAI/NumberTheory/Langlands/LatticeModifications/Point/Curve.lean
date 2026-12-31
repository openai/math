
module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Flare.Burst
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Grid
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith

/-!
# Shifted grid for mixed charges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

variable {I : Type*} [LinearOrder I] [OrderTop I]

def Shade.code : Shade I → Option (Bool × I)
| .hi i _ => some (false,i)
| .lo i _ => some (true,i)
| .tip => none

instance [Fintype I] : Fintype (Shade I) :=
  Fintype.ofInjective Shade.code (by
    rintro (i|i|i) (j|j|j) <;> simp [Shade.code])

instance [Fintype I] : LinearOrder (Shade I) :=
  LinearOrder.lift' _ (Fintype.equivFin _).injective

namespace Flare

variable [Fintype I]
open Insertion Shade

def base (f : Flare I) (x : I → ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (f.toll x)

lemma base_le (f : Flare I) (x : I → ℝ) (c : Shade I) : f.base x ≤ f.toll x c :=
  Finset.inf'_le _ (Finset.mem_univ _)

lemma glow (f : Flare I) {x : I → ℝ} (nonneg : ∀ i, 0 ≤ x i) (lit : ∃ i, x i = 0) :
    f.Glow x (f.base x) :=
  ⟨f.base_le x, lit, nonneg⟩

variable {J : Type*} [LinearOrder J] [Fintype J] {f : Flare I} {x : I → ℝ}

structure Shifted (f : Flare I) (J : Type*) [Fintype J] where
  step : ℝ
  τ : ℝ
  tol : 0 < τ
  room : step * (Fintype.card J * Fintype.card (Shade I)) + τ ≤ f.slack
  guard : 2 * τ < step

namespace Shifted
variable (s : Shifted f J)

omit [LinearOrder J] in
lemma step_pos : 0 < s.step := by linarith only [s.tol,s.guard]

def grid (x : I → ℝ) : Grid J (Shade I) :=
  Shift.grid J s.step (f.flower x)

/-- Site-independent intercept, for pricing. -/
def intercept (j : J) (c : Shade I) :=
  f.toll (fun _ => 0) c + s.step * Shift.weight j c

variable (g : f.Glow x (f.base x))
include g

lemma cost_lb (j) (c) :
    f.toll x c ≤ (s.grid x).cost j c :=
  (g.toll_le c).trans (Shift.bounds s.step_pos.le (f.flower x) j c).1

lemma bid_lb (j) : f.base x ≤ (s.grid x).bid j :=
  Finset.le_inf' _ _ (fun c _ => (f.base_le x c).trans (s.cost_lb g j c))

lemma bid_ub (j) : (s.grid x).bid j + s.τ ≤ f.base x + f.slack := by
  obtain ⟨c,_,e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (f.toll x)
  change f.base x = f.toll x c at e
  have eq := g.flower_eq (c:=c) (by unfold hot; rw [e]; exact le_add_of_nonneg_right f.small.le)
  have h := ((s.grid x).bid_le j c).trans (Shift.bounds s.step_pos.le (f.flower x) j c).2
  rw [eq,←e] at h
  linarith only [h,s.room]

lemma close_hot {j c} (e : c ∈ (s.grid x).close s.τ j) :
    f.hot x (f.base x) c :=
  (s.cost_lb g j c).trans ((Grid.mem_close.mp e).trans (s.bid_ub g j))

lemma color_hot (c) (e : c ∈ colors ((s.grid x).close s.τ)) :
    f.hot x (f.base x) c := by
  obtain ⟨j,h⟩ := (mem_colors c).mp e
  exact s.close_hot g h

lemma cost_eq (j) {c} (h : f.hot x (f.base x) c) :
    (s.grid x).cost j c = s.intercept j c + f.mul c * x c.idx := by
  unfold grid intercept
  dsimp only [Shift.grid]
  rw [g.flower_eq h,f.toll_linear x c]
  exact add_right_comm _ _ _

lemma offer (j) {c d p} (pay : f.Accept x c d p)
    (ad : 1 ≤ d) (scale : f.base x + 1 ≤ d)
    (ok : c ≠ tip) :
    (s.grid x).bid j ≤ s.intercept j c + f.mul c * p := by
  rw [intercept, add_right_comm]
  apply le_trans _ (add_le_add_left (g.wage ad scale pay ok) _)
  rcases le_total (f.toll x c) (f.base x + f.slack) with l|l
  · rw [min_eq_left l,←g.flower_eq (show f.hot x (f.base x) c from l)]
    exact (s.grid x).bid_le j c
  · rw [min_eq_right l]
    apply le_trans ?_ (le_add_of_nonneg_right (mul_nonneg s.step_pos.le (Nat.cast_nonneg _)))
    linarith only [s.bid_ub g j,s.tol]

variable {N : ℕ} (L : ℝ → Finset I)
  (law : ∀ d ∈ Set.Icc 1 f.D, (∀ i, f.near x d i → i ∈ L d) ∧
    (L d).card ≤ N+1)
include law

lemma regular : (s.grid x).Regular N s.τ :=
  ⟨s.tol.le, Shift.sorted s.tol.le s.guard _, (g.count L law (s.color_hot g)).1⟩

lemma wave [Nonempty J] (ch : Chamber N ((s.grid x).close s.τ))
    (hi : tip ∉ colors ((s.grid x).close s.τ)) :
    f.base x ≤ 0 ∧ (L 1).card = N+1 :=
  match (g.count L law (s.color_hot g)).2 ch.card_eq with
  | .inl h => h.2
  | .inr l => (hi l.1).elim

end Shifted
end Flare
end OAI.NumberTheory.Langlands.LatticeModifications.Point
