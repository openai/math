module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Boom
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Stow

/-!
# Digit move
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
  {q : Finset (K p)} {τ : Tap p b.k.Keys} {L L' : ℝ}
  (g : Sun q τ.base L b.reach L' (2*b.reach))

local notation "Bay" => Band l g.X
local notation "ev" => voice l g.X
local notation "pin" => Gauge S.n Unit

variable {A : Type} {k : l.Tack}

/-- Read controls in strip coordinates. -/
def hoist (f : k.Keys → A) : k.bands.Strip Unit A := fun i _ => f i

open Bands

private lemma trim_dial (d : b.k.Keys → WI p) :
    ∃ f : pin (Bay).WB, (∀ t, Cape Sea (Gauge.map (ev t).wb f) (2*g.gust t)) ∧
      ∀ (t : g.X.Pt) (v : Ball p), t g.T = v →
        Gauge.map (ev t).wb f = wake (hoist (τ.play d v)) := by
  refine ⟨(hoist (τ.arc l d g)).u, fun t => ?_, fun t v e => ?_⟩
  · rw [Strip.u_along]
    have h := g.gust_nonneg t
    exact ⟨by positivity, Strip.clean h (fun i _ => τ.wb_le l d g t i)⟩
  · rw [Strip.u_along, wake, Strip.u_along]
    congr 1
    funext i _
    exact τ.wb_play l d g t v e i

/-- Arc within reach of the tests. -/
def Ride (X : Sheet p) (y : X.Pt → a.String z) (t : X.Pt) (W : ℝ) (N : ℕ) : Prop :=
  ∃ r : (a.scene z).Path X.A, (∀ v, r.strings v () = y v) ∧ r.Harbor W N ∧
    r.tune.Size W ∧ (r.evalTune t).Size 0

theorem digit [MatchAPI] {N} (hull : a.Hull N)
    (many : (b.k.fieldSize:ℝ) ≤ 2 * q.card) (few : (q.card:ℝ) ≤ b.k.fieldSize)
    {W} (pos : 0 ≤ L') (budget : 8 * (b.k.fieldSize * L') ≤ W)
    (clear : Clear z (b.slip + 4*(b.k.fieldSize * L')))
    (hn : n < b.k.taps)
    {d : b.k.Keys → WI p} {x : a.String z} (ready : a.Stowed b n (hoist d) x) :
    ∃ y : g.X.Pt → a.String z, Ride g.X y g.t W N ∧ y g.t = x ∧
      (∀ t, a.Moored N (y t)) ∧
      ∀ t, Sunlit g t → ∀ v : Ball p, t g.T = v →
        a.Stowed b (n+1) (hoist (τ.play d v)) (y t) := by
  obtain ⟨G₀, u₀, start, Gs, us⟩ := ready
  obtain ⟨f, cape, land⟩ := trim_dial g d
  have home := land g.t τ.base g.origin
  rw [τ.play_base] at home
  rw [←home] at start Gs
  obtain ⟨G, eqG, gs⟩ := sheets g many hn f Gs
  obtain ⟨u, equ, gro, gain⟩ := topsails g few us
  have clr : Clear z (b.slip + 2 * (b.k.fieldSize * (2*L'))) :=
    clear.mono (by linarith)
  have upper (t) : 2*g.gust t ≤ 2*L' := by linarith [g.gust_le pos t]
  have atPts (t) : a.Sound z Sea b.k (Gauge.map (ev t).wb f)
      (rows (ev t).wb G) (a.jibs (ev t).wb u) b.slip (2*g.gust t) :=
    ⟨cape t, clr.mono (by gcongr; exact g.gust_le pos t),
     fun r => (gs t r).mono (by gcongr; exact b.slip_reserve hn r), gro t⟩
  obtain ⟨r, hbj, size, out⟩ := receive (b := W) hull b.slip_pos
    (show 0 ≤ 2*L' by positivity) (by linarith) clr _ upper atPts
  have g0 : 2*g.gust g.t = 0 := by
    rw [Sun.gust, g.origin, max_eq_right τ.base.property, Real.log_one, mul_zero]
  rw [←eqG, ←equ] at start
  refine ⟨_, ⟨r, fun _ => rfl, hbj, size, (out g.t).2.2 g0⟩,
    (out g.t).1.unique start b.slip_pos, fun t => (out t).2.1, ?_⟩
  intro t ht v hv
  erw [Stowed, ←land _ _ hv]
  exact ⟨_, _, (out t).1, fun r => (gs t r).mono
    (le_add_of_nonneg_right (by have := g.gust_nonneg t; positivity)), gain t ht⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
