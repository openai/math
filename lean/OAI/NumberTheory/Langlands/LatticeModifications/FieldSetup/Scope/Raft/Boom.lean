module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Hawser
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Tap
public import OAI.NumberTheory.Langlands.LatticeModifications.Lace

/-!
# Assembling loaded seams and auxiliaries
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open Wall Gale _root_.OAI.NumberTheory.Langlands.Witt Escape
open Rig (WI WR dep iDep Band voice)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (a : l.Raft) (z : S.Timbre p) (b : l.Turn)

open scoped AtSea

local notation "Sea" => l.field.osc

open Rig (Sun Tap Ball)
open Gauge (Beat)

variable {a b z} {n : ℕ}
  {q : Finset (K p)} {T₀ : K p} {L L' : ℝ}
  (g : Sun q T₀ L b.reach L' (2*b.reach))

local notation "Bay" => Band l g.X
local notation "ev" => voice l g.X
local notation "pin" => Gauge S.n Unit

private lemma breeze (many : (b.k.fieldSize:ℝ) ≤ 2 * q.card) (n : ℕ) (r : l.Tack) :
    ∃ w : (Bay).B, (ev g.t).app w = 1 ∧
      ∀ t, ‖(ev t).app w‖ ≤ Real.exp (b.reserve n r -
        (b.reserve (n+1) r + 2*(b.k.press r * (2*g.gust t)))) := by
  obtain ⟨w, e, h⟩ := g.vane_pow l (by linarith [b.reach_pos]) (8*b.k.press r) (l.lap b.k.e)
  refine ⟨w, e, fun t => (h t).trans (Real.exp_le_exp.mpr ?_)⟩
  rw [← Nat.cast_pow, Nat.cast_mul]
  change (↑(8:ℕ)*(b.k.press r:ℝ))/b.k.fieldSize * _ ≤ _
  rw [div_mul_eq_mul_div, div_le_iff₀ b.k.size_pos, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_right many
    (mul_nonneg (Nat.cast_nonneg (b.k.press r)) (g.gust_nonneg t)), b.drop n r]

lemma sheets (many : (b.k.fieldSize:ℝ) ≤ 2 * q.card) (hn : n < b.k.taps)
    (f : pin (Bay).WB)
    {x : Rows l (Sea).WB}
    (hx : ∀ r, Beat (cuff Sea b.k (Gauge.map (ev g.t).wb f) r) (x r) (b.reserve n r)) :
    ∃ y : Rows l (Bay).WB, rows (ev g.t).wb y = x ∧
      ∀ t r, Beat (cuff Sea b.k (Gauge.map (ev t).wb f) r) (rows (ev t).wb y r)
        (b.reserve (n+1) r + 2*(b.k.press r * (2*g.gust t))) := by
  simp only [← cuff_map, rows] at hx ⊢
  choose w one hw using breeze g many n
  choose y eq hy using fun r => load_seam (hx r) (one r) (hw r) b.slip_pos
    (fun t => (b.slip_reserve hn r).trans (le_add_of_nonneg_right (by
      have := g.gust_nonneg t; positivity)))
  exact ⟨y, funext eq, fun t r => hy r t⟩

def Sunlit (t : g.X.Pt) := ∃ x ∈ q, ‖t g.T - x‖ ≤ Real.exp (-b.reach)

lemma topsails (few : (q.card:ℝ) ≤ b.k.fieldSize)
    {x : a.Jibs (Sea).WB}
    (hx : ∀ i j, ‖x i j‖ ≤ Real.exp (-b.aux (b.now n))) :
    ∃ y : a.Jibs (Bay).WB, a.jibs (ev g.t).wb y = x ∧
      (∀ t i, (a.yard Sea (a.jibs (ev t).wb y) i).Clean (4*(b.k.fieldSize * (2*g.gust t)))) ∧
      ∀ t, Sunlit g t → ∀ i j, ‖a.jibs (ev t).wb y i j‖ ≤ Real.exp (-b.aux (b.now (n+1))) := by
  obtain ⟨w, one, growth, gain⟩ := g.backlight l
  refine ⟨fun i j => ease w (x i j), ?_, ?_, ?_⟩
  · exact funext (fun i => funext (fun j => ease_one _ one))
  · intro t i
    have pos := g.gust_nonneg t
    refine Step.upper_clean _ (by positivity) (fun j => ?_)
    rw [← neg_neg (4*_)]
    refine ease_bound (hx i j) ((growth t).trans (Real.exp_le_exp.mpr ?_))
    linarith [b.aux_pos (b.now n), mul_le_mul_of_nonneg_right few pos,
      mul_nonneg b.k.size_pos.le pos]
  · intro t h i j
    refine ease_bound (hx i j) ((gain t h).trans (Real.exp_le_exp.mpr ?_))
    linarith [b.aux_pos (b.now n), b.aux_reach (b.now (n+1))]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
