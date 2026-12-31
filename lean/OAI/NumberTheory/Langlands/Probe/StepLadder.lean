module

public import OAI.NumberTheory.Langlands.Probe.TowerAPI
public import OAI.NumberTheory.Langlands.Probe.Splinter.SplinterMap
public import OAI.NumberTheory.Langlands.Probe.AscentAPI
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Ladders of approximate cuts

Fix `X` and cut point `p`. On each level `i`, take as rung zero
the cut at `p` plus a small offset. Pass down one floor to produce
numbered rungs inductively: the next rung is the push of the
previous rung from the next level. This makes the sequence monotone
and with controlled errors; monotonicity follows at the start
via scale separation, and propagates readily.

Ascents of these ladders on neighboring levels are compatible:
both are ascents for the tail ladder.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Limits TriCat Splinter

variable {C : TriCat.{0}} {T : Tower C}

namespace Tower

def push {X : C} (i : ℕ)
    (v : Splinter (T.atObj (i+1) X)) : Splinter (T.atObj i X) :=
  map v (T.f_exact i) (T.conn i X)

lemma push_mono {X : C} (i : ℕ) {v w : Splinter (T.atObj (i+1) X)}
    (h : v ≤ w) : push i v ≤ push i w :=
  map_mono _ _ h

end Tower

namespace Steps

open Tower

variable (s : Steps T)

def rung (p : ℝ) (X : C) (i : ℕ) : ℕ → Splinter (T.atObj i X)
  | 0 => cut (s.P i) _ (p + s.ε i)
  | n+1 => push i (rung p X (i+1) n)

variable (p : ℝ) (X : C) (i : ℕ)

lemma rung_succ (n : ℕ) :
    s.rung p X i (n+1) = push i (s.rung p X (i+1) n) := by rw [rung]

lemma rung0_band :
    (s.rung p X i 0).Band (s.P i) (p + s.ε i) (p + s.ε i) := by
  rw [rung]
  exact cut_band _ _ _

lemma rung_band (n : ℕ) :
    (s.rung p X i n).Band (s.P i) (p - s.ε i / 2) (p + s.ε i) := by
  induction n generalizing i with
  | zero => exact (s.rung0_band p X i).mono (by linarith [s.pos i]) le_rfl
  | succ n ih =>
    rw [rung_succ]
    have h := (s.strict i).high (ih (i+1)).1
    have l := (s.strict i).low (ih (i+1)).2
    exact ⟨(s.P i).high_mono h (by linarith [s.step i]),
      (s.P i).low_mono l (by linarith [s.step i, s.pos i])⟩

lemma rung_mono (n : ℕ) : s.rung p X i n ≤ s.rung p X i (n+1) := by
  induction n generalizing i with
  | zero => exact le_of_phase (s.rung0_band p X i).1 (s.rung_band p X i 1).2
  | succ n ih =>
    rw [rung_succ, rung_succ]
    exact push_mono i (ih _)

abbrev Peak (t : Splinter (T.atObj i X)) : Prop :=
  Ascent (s.P i) (p - s.ε i) (p + s.ε i) (s.rung p X i) t

lemma peak (a : AscentAPI) : ∃ t, s.Peak p X i t :=
  a (s.complete i) (by linarith [s.pos i]) (by linarith [s.pos i])
    (by linarith [s.small i]) (s.rung_band p X i) (s.rung_mono p X i)

lemma z_push (v : Splinter (T.atObj (i+1) X)) :
    (s.P i).Z (push i v).A = (s.P (i+1)).Z v.A :=
  s.charge i _

lemma z_rung_succ (n : ℕ) :
    (s.P i).Z (s.rung p X i (n+1)).A = (s.P (i+1)).Z (s.rung p X (i+1) n).A := by
  rw [rung_succ, z_push]

lemma compat {v : Splinter (T.atObj i X)} (hv : s.Peak p X i v)
    {u : Splinter (T.atObj (i+1) X)} (hu : s.Peak p X (i+1) u) :
    ∃ e : (T.f i).obj u.A ≅ v.A,
      e.hom ≫ v.i = (T.f i).map u.i ≫ (T.conn i X).hom := by
  have k : Ascent (s.P i) (p - s.ε i) (p + s.ε i) (fun n => s.rung p X i (n+1))
      (push i u) := by
    refine ⟨hv.tail.seq, ?_, fun n => ?_, ?_⟩
    · exact ⟨(s.P i).high_mono ((s.strict i).high hu.band.1)
        (by linarith [s.pos i, s.step i]),
        (s.P i).low_mono ((s.strict i).low hu.band.2) (by linarith [s.pos i, s.step i])⟩
    · rw [rung_succ]
      exact push_mono i (hu.le n)
    · simp_rw [z_rung_succ, z_push]
      exact hu.lim
  exact k.iso hv.tail (by linarith [s.pos i]) (by linarith [s.small i])

end Steps
end OAI.NumberTheory.Langlands.Probe
