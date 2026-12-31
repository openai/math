
module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Curve
import Mathlib.Tactic.Linarith

/-!
# Low-charge echo

If a chamber involving the terminal color has small penalty, on the scale of
the longest fees (not necessarily the tiny shift resolving metric charges),
its colors lie in an ordinary tie at that long scale.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Flare

variable {I : Type*} [LinearOrder I] [OrderTop I]
open Insertion Shade

def Written (f : Flare I) (x : I → ℝ) (b : ℝ) (c : Shade I) :=
  f.toll x c ≤ b + f.D * f.slack

namespace Glow

variable {f : Flare I} {x : I → ℝ} {b : ℝ} (g : f.Glow x b)
  (e : f.Written x b tip)
include e

lemma far : 3*f.D/8 ≤ b := by
  change f.D - 1 ≤ _ at e
  linarith only [e,f.vast,mul_le_mul_of_nonneg_left f.tiny (by linarith only [f.vast] : 0 ≤ f.D)]

include g

lemma turn : x ⊤ = 0 :=
  g.terminal (by linarith only [far e,f.vast])

lemma through (i : I) : -f.D/32 ≤ x i - f.D * f.t i := by
  by_cases h : i = ⊤
  · rw [h,f.last,mul_zero,g.turn e]
    linarith only [f.vast]
  linarith only [g.lo i h,mul_le_mul_of_nonneg_right
    (show f.D - 1 ≤ b + f.D * f.slack from e) (f.pos h).le,f.off_big h,
    mul_le_mul_of_nonneg_left (f.slim_tiny h) (by linarith only [f.vast] : 0 ≤ f.D)]

lemma no_high (i : I) (h) : ¬ f.Written x b (.hi i h) := by
  intro hc
  have D0 : 0 ≤ f.D := by linarith only [f.vast]
  have p := ((div_le_iff₀ f.slim).mp hc).trans (mul_le_of_le_one_right
    (add_nonneg (by linarith only [far e,D0] : 0 ≤ b) (mul_nonneg D0 f.small.le)) f.thin)
  have pos : 0 < f.D - 1 := by linarith only [f.vast]
  linarith only [g.through e i,p,g.top,mul_le_mul_of_nonneg_left f.tiny D0,
    mul_le_mul_of_nonneg_left (f.three h) pos.le,f.vast]

lemma reads {c} (hc : f.Written x b c) : f.near x f.D c.idx := by
  cases c with
  | hi i h => exact (g.no_high e i h hc).elim
  | lo i h =>
    intro j
    simp only [idx]
    have u := (div_le_iff₀ (f.pos h)).mp hc
    linarith only [u,mul_le_mul_of_nonneg_right g.top (f.pos h).le,
      mul_le_mul_of_nonneg_left (f.slim_tiny h) (by linarith only [f.vast] : 0 ≤ f.D),
      f.off_small i,g.through e j,f.vast]
  | tip =>
    intro j
    rw [idx,g.turn e,f.last,mul_zero]
    linarith only [g.through e j,f.vast]

lemma reader_inj {c d} (hc : f.Written x b c) (hd : f.Written x b d)
    (eq : c.idx = d.idx) : c = d := by
  cases c <;> cases d
  all_goals first
    | rfl
    | exact (g.no_high e _ _ hc).elim
    | exact (g.no_high e _ _ hd).elim
    | skip
  · exact (Shade.lo.injEq ..).mpr eq
  · rename_i h; exact (h eq).elim
  · rename_i h; exact (h eq.symm).elim

end Glow

namespace Shifted

variable [Fintype I] {J : Type*} [LinearOrder J] [Fintype J] {f : Flare I}
  {x : I → ℝ} (g : f.Glow x (f.base x)) (s : Shifted f J)
  {N : ℕ} (d : 0 < N) {A : J → Finset (Shade I)} (ch : Chamber N A)
  (cheap : (s.grid x).penalty A * (N+1) ≤ f.D * f.slack / 2)
include g d ch cheap

lemma written (c) (mem : c ∈ colors A) : f.Written x (f.base x) c := by
  rw [← ch.spans d] at mem
  obtain ⟨j,hj,hc⟩ := Finset.mem_biUnion.mp mem
  have n : (A j).card ≤ N+1 :=
    (Finset.card_le_card (fun i hi => (mem_colors i).mpr ⟨j,hi⟩)).trans ch.card_le
  have n' : ((A j).card : ℝ) ≤ N+1 := by exact_mod_cast n
  unfold Written
  linarith only [cheap,mul_le_mul_of_nonneg_left n' ((s.grid x).penalty_nonneg A),
    show (s.grid x).cost j c - (s.grid x).bid j ≤ _ from Grid.penalty_close hj hc,
    s.cost_lb g j c,s.bid_ub g j,s.tol,
    mul_le_mul_of_nonneg_right f.vast f.small.le]

lemma echo [Nonempty J] (low : tip ∈ colors A)
    (L : Finset I) (law : (∀ i, f.near x f.D i → i ∈ L) ∧ L.card ≤ N+1) :
    0 < f.base x ∧ ⊤ ∈ L ∧ L.card = N+1 := by
  have r := s.written g d ch cheap
  have t := r _ low
  refine ⟨by linarith only [Glow.far t,f.vast], law.1 _ (g.reads t t), le_antisymm law.2 ?_⟩
  apply ch.card_eq.ge.trans
  exact Finset.card_le_card_of_injOn idx
    (fun c hc => law.1 _ (g.reads t (r c hc)))
    (fun _ h _ k => g.reader_inj t (r _ h) (r _ k))

end Shifted
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Flare
