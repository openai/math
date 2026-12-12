module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Apartment data

An apartment is specified by two readings of the hub, i.e. additive
coordinate systems; we consider those admitting adaptation at
every tuple of parameters (`Clear`). In particular one can choose
field-linear combinations as in *Arithmetic estimates* B6; for some purposes we'll
use just a shear in dimension two.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

/-- Position in an apartment: bottom and top temperatures on each axis. -/
abbrev Pos (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

variable {n : ℕ}

namespace Pos

variable (p : Pos n)

lemma b_abs (i) : |p.1 i| ≤ ‖p‖ :=
  (norm_le_pi_norm p.1 i).trans (norm_fst_le p)

lemma t_abs (i) : |p.2 i| ≤ ‖p‖ :=
  (norm_le_pi_norm p.2 i).trans (norm_snd_le p)

lemma norm_le {R : ℝ} (h : 0 ≤ R) (hb : ∀ i, |p.1 i| ≤ R) (ht : ∀ i, |p.2 i| ≤ R) :
    ‖p‖ ≤ R :=
  max_le ((pi_norm_le_iff_of_nonneg h).mpr hb) ((pi_norm_le_iff_of_nonneg h).mpr ht)

def tail (p : Pos (n+1)) : Pos n := (fun i => p.1 i.succ, fun i => p.2 i.succ)

lemma norm_tail (p : Pos (n+1)) : ‖p.tail‖ ≤ ‖p‖ :=
  p.tail.norm_le (norm_nonneg _) (fun _ => p.b_abs _) (fun _ => p.t_abs _)

end Pos

variable {X Y : Type}

structure Chart (g : AddCommGroup X) (k : AddCommGroup Y) (n : ℕ) where
  B : Y ≃+ (Fin n → X)
  T : Y ≃+ (Fin n → X)

/-- A plan for which coordinate pairs with which, with an adapted
coordinate system. -/
structure Plan (g : AddCommGroup X) (k : AddCommGroup Y) (n : ℕ) where
  E : Y ≃+ (Fin n → X)
  b : Equiv.Perm (Fin n)
  t : Equiv.Perm (Fin n)

variable {g : AddCommGroup X} {k : AddCommGroup Y}

def Plan.pos (q : Plan g k n) (p : Pos n) : Pos n :=
  (fun i => p.1 (q.b i), fun i => p.2 (q.t i))

lemma Plan.norm_pos_le (q : Plan g k n) (p : Pos n) : ‖q.pos p‖ ≤ ‖p‖ :=
  (q.pos p).norm_le (norm_nonneg _) (fun _ => p.b_abs _) (fun _ => p.t_abs _)

namespace Chart

variable (c : Chart g k n)

/-- Triangularity. -/
structure Fits (p : Pos n) (q : Plan g k n) : Prop where
  low (i) (y) : (∀ j, p.1 j ≤ p.1 (q.b i) → c.B y j = 0) → q.E y i = 0
  high (i) (y) : (∀ j, p.2 (q.t i) ≤ p.2 j → c.T y j = 0) → q.E y i = 0

def Clear : Prop := ∀ p, ∃ q, c.Fits p q

end Chart
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
