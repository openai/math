/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Kick

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


/-- Actual index r+1. -/
abbrev nr (r : d.Run) : ℕ := r.val+1

section
variable (d q)

/-- Phase reached in storage after k rounds. -/
def φ (k : ℕ) : ℝ := if d.rank then k else 0

/-- Room for span estimates, allowing for the storage clip error. -/
def room (K : ℝ) := K * q.δ d * (1+q.C+d.N*q.tail)

lemma room_bounds {K : ℝ} (ge : 1 ≤ K) :
    0 < room d q K ∧ K*q.δ d ≤ room d q K ∧ q.δ d * q.C ≤ room d q K ∧
    d.N * q.tail * (K*q.δ d) ≤ room d q K := by
  have := q.clip
  have := q.δ_pos d
  have := q.tail_pos
  have : 0 < K := by linarith
  unfold room
  refine ⟨by positivity, le_mul_of_one_le_right (by positivity) (by cash), ?_, ?_⟩
  · gcongr <;> cash
  · rw [mul_comm _ (K*_)]
    gcongr; linarith

end

namespace Play
variable (p : Play d q ε V)

/-- One raw midpoint step. -/
def tick (r : d.Run) (W : (V ×ₕ V).Flag) (t h : ℝ) (X : (V ×ₕ V).Flag) :=
  (p.kick (nr r) W 1 t h X).seg (p.kick (nr r) W (-1) t h X) (std (1/2:ℝ))

/-- Canonical start of a round: main. -/
def lead (r : d.Run) := p.y.base + p.P.scale (std (Prism.rampAmt d q r.val))

/-- Mark the storage target after k rounds. -/
def store (S : ℕ → V.Flag) (k : ℕ) := (p.M 0).move (S k)


def opening (S : ℕ → V.Flag) (r : d.Run) :=
  ((p.M (nr r)).move (p.lead r)).prod (p.store S r.val)

def ending (S : ℕ → V.Flag) (r : d.Run) := (p.goal r).prod (p.store S (nr r))

/-- Price-independent runway provided by sticky analysis.
Each round must be able to approach its ending by running raw ticks. -/
structure Run (K : ℝ) (S : ℕ → V.Flag) : Prop where
  zero : Span (S 0) p.y.base 0
  approx (k) : k ≤ d.N → Span (S k) (p.Y (std (φ d k))) (20*room d q K)
  approach (r : d.Run) (W : (V ×ₕ V).Flag) (gw : p.Gate (nr r) W)
    (reach : ℝ → (V ×ₕ V).Flag → Prop)
    (start : ∃ X, reach 0 X ∧ Span X (p.opening S r) 0)
    (idle : ∀ t u, t ≤ u → ∀ X, reach t X → reach u X)
    (step : ∀ t h, 0 ≤ t → 0 < h → t+h ≤ q.C →
      ∀ X, reach t X → reach (t+h) (p.tick r W t h X)) (e : ℝ) (ep : 0 < e) :
    ∃ X, reach q.C X ∧ Span X (p.ending S r) e

end Play
