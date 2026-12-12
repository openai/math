module

public import OAI.Analysis.Harmonic.Subharmonic
public import OAI.Analysis.Harmonic.CircleMeasure

/-!
# Disk returns to a small hole

In a line with 1 or 2 punctures. We specify

* a base lemma returning analytic disks visiting the tiny target
  on a large part of their boundary, with depth under control;
* a cut lemma for further controlling lifted quantities on the
  entire disk, given an appropriate potential.

For example, given a cover and a height to control on its sheets,
use base, lift to the cover, then supply as cut potential a positive
(super)harmonic function on the base disk dominating the lift's
height after normalization.

The main assembly node is `StoppingDisks`.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

open Metric Set Real

/-- Not too close to any puncture (including infinity). -/
def Clear (p : Bool → ℂ) (D : ℝ) (z : ℂ) : Prop :=
  ∀ i, exp (-D) ≤ dist z (p i) ∧ dist z (p i) ≤ exp D

theorem Clear.mono {p : Bool → ℂ} {D D' : ℝ} {z : ℂ}
    (h : Clear p D z) (hd : D ≤ D') : Clear p D' z :=
  fun i => ⟨(exp_le_exp.mpr (neg_le_neg hd)).trans (h i).1,
    (h i).2.trans (exp_le_exp.mpr hd)⟩

theorem Clear.ne {p : Bool → ℂ} {D : ℝ} {z : ℂ}
    (h : Clear p D z) (i : Bool) : z ≠ p i :=
  dist_pos.mp ((exp_pos _).trans_le (h i).1)

/-- A return disk. Its projection avoids the target's inner disk
(or a smaller disk if starting too close) and reaches the outer disk
on most of the boundary. -/
structure Returns (p : Bool → ℂ) (H B ε : ℝ) (x t : ℂ) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f (closedBall 0 1)
  center : f 0 = x
  core : ∀ z ∈ closedBall 0 1, Clear p (B * H) (f z)
  avoid : ∀ z ∈ closedBall 0 1, min (dist x t) (exp (-4.75 * H)) ≤ dist (f z) t
  hit : ∃ q : C(Circle, ℝ), (∀ z, 0 ≤ q z) ∧ (∫ z, q z ∂circleMeasure) < ε ∧
    ∀ z, q z < 1 → dist (f z) t < exp (-4.25 * H)

theorem Returns.mono {p : Bool → ℂ} {H B B' ε ε' : ℝ} {x t : ℂ} {f : ℂ → ℂ}
    (h : Returns p H B ε x t f) (hBH : B * H ≤ B' * H) (he : ε ≤ ε') :
    Returns p H B' ε' x t f := by
  obtain ⟨q, hq, hav, hc⟩ := h.hit
  exact ⟨h.analytic, h.center, fun z hz => (h.core z hz).mono hBH,
    h.avoid, q, hq, hav.trans_le he, hc⟩

/-- Base lemma plus cut lemma. Duplicate a puncture if needed.

All quantifiers are finite-scale in H; the coefficient B needn't depend
on the scale or geometry, only the desired failure probability bound ε
and the input budget coefficient A. -/
structure StoppingDisks : Prop where
  base : ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε →
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ p : Bool → ℂ, ∀ H : ℝ, 1 ≤ H → ∀ x t : ℂ,
        Clear p (A * H) x → dist x t ≤ exp (A * H) →
          ∃ f, Returns p H B ε x t f
  cut : ∀ {p : Bool → ℂ} {H B ε : ℝ} {x t : ℂ} {f : ℂ → ℂ},
    Returns p H B ε x t f →
    ∀ V : ℂ → ℝ, ContinuousOn V (closedBall 0 1) →
      (∀ z ∈ closedBall 0 1, 0 ≤ V z) → V 0 < 1 →
      Subharmonic (-V) {z ∈ closedBall 0 1 | V z ≤ 1} →
        ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 1) ∧ g 0 = 0 ∧
          MapsTo g (closedBall 0 1) (ball 0 1) ∧
          (∀ z ∈ closedBall 0 1, V (g z) < 1) ∧
          Returns p H B (ε + V 0) x t (f ∘ g)

/-- Additional assembly node, for the cylinder case. Logarithmic
coordinate controlled on the whole disk. -/
def CylinderReturns : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ H : ℝ, 1 ≤ H → ∀ x t : ℂ, ‖x‖ ≤ H → ‖t‖ ≤ exp H →
        ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall 0 1) ∧ f 0 = x ∧
          (∀ z ∈ closedBall 0 1, ‖f z‖ ≤ B * H) ∧
          Returns 0 H B ε (Complex.exp x) t (Complex.exp ∘ f)

end OAI.NumberTheory.Transcendence.Schanuel.DiskReturn
