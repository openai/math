module

import OAI.NumberTheory.Langlands.BLine.LineBasic
public import OAI.NumberTheory.Langlands.Digit.WideMotion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary.OrdinaryStencil
import OAI.NumberTheory.Langlands.Digit.MovesBound
import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryLimit

/-! # Stronger ordinary stencil -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Filter Topology BLine

namespace Digit
variable {p : ℕ} [Fact p.Prime]
variable {L : ℕ → Type} [∀ i, AddCommGroup (L i)] {s : Scale}
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {U : Tilt p (Cp p) → OShell p L}

variable [∀ i, Finite (L i)] [∀ i, PPower p (L i)] [API]

theorem WideMovesOn.between (w : WideMovesOn s S V U) :
    ∃ a b, ∀ z, pt z ∈ V → s.Between a b (U z) := by
  obtain ⟨a,b,h⟩ := w.shows
  exact ⟨a,b,fun z hz => h.mono fun _ hi =>
    ⟨hi.presented.isShell hz, hi.betweenOn hz⟩⟩

theorem WideMovesOn.valid (w : WideMovesOn s S V U) {z} (hz : pt z ∈ V) :
    (s.geom p L).valid (U z) := by
  obtain ⟨a,b,h⟩ := w.between
  exact ⟨a,b,h z hz⟩

private theorem OMovesOn.quiet [s.Rate L] (ho : IsOpen V) (w : OMovesOn s S V U) : Quiet s V U := by
  intro z hz ε hε
  obtain ⟨W,hW,hW'⟩ := w.equicont z hz (ε/2) (by positivity)
  filter_upwards [continuous_pt.continuousAt (ho.mem_nhds hz), hW] with y hy hy'
  exact lt_of_le_of_lt (le_of_tendsto (Scale.tendsto_dSq (w.valid hy) (w.valid hz))
    (hW'.mono fun i hi => (hi y hy').le)) (half_lt_self hε)

end Digit

namespace ArithmeticIntersections.Meters.Ordinary
variable {p : Nat.Primes}

local notation "Gr" => Tilt p (Cp p)

open Digit

inductive MotionPlus (o : OrdFrame) (S : Study Gr) (V : Set (BLine Gr)) :
    ∀ A, (Gr → (samples o).Draw p A) → Prop
  | mk (D : o.replica) [∀ i, PPower p (D.seq i)]
      (U : Gr → OShell p (fun i => D.seq i))
      (hU : WideMovesOn o.digitScale S V U)
      (quiet : Quiet o.digitScale V U) :
      MotionPlus o S V D.obj.lab (fun z => .mk (σ := samples o) (p := p) ⟨D, U z⟩)

def strong (o : OrdFrame) : Stencil (samples o) := fun _ S V => MotionPlus o S V

theorem stencil_le [API] (o : OrdFrame) (S : Study Gr) {V} (ho : IsOpen V) :
    stencil o p S V ≤ strong o p S V := by
  intro A x hx
  cases hx with
  | mk D U hU =>
    have : o.digitScale.Rate (fun i => D.seq i) := ⟨o.finiteRate D⟩
    exact MotionPlus.mk D U (.inl hU) (hU.quiet ho)

theorem strong_valid [API] (o : OrdFrame) (Y : Shots o.kit) (E : Extra o Y) :
    (strong o).Valid (script o Y E) := by
  intro p S V A hV _ x hx
  cases hx with
  | mk D U hU q =>
    have : o.digitScale.Rate (fun i => D.seq i) := ⟨o.finiteRate D⟩
    constructor
    · obtain ⟨a,b,hb⟩ := hU.between
      refine ⟨(2 * (max b 0 - min a 0))^2 * (o.digit p D).mass, fun z hz => ?_⟩
      have ok : Name.ok (p := p) ⟨D, U z⟩ := ⟨inferInstance, hU.valid hz⟩
      simpa only [Samples.Draw.sq, script, samples, ite_eq_left ok] using
        (hb z hz).window.dSq_std_bound
    · intro z hz ε hε
      filter_upwards [continuous_pt.continuousAt (hV.mem_nhds hz), q z hz ε hε] with y hy small
      exact ⟨_, small, .inl ⟨rfl, Test.dist D (hU.valid hy) (hU.valid hz)⟩⟩

end ArithmeticIntersections.Meters.Ordinary

end OAI.NumberTheory.Langlands
