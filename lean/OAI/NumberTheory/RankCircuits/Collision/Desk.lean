/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Ideal
public import OAI.NumberTheory.RankCircuits.Assembly.Layout
public import OAI.NumberTheory.RankCircuits.SQ.Eng.Board

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly.Layout
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Square Igneous Freeze SQ Eng

variable {I E : Type} (L : Layout I E) (z : Archive)

def board (j : L.d.Reg) (ε : ℝˢ) : Board z.main (I × Bool) where
  s i := (L.slot i).slot ε
  d i := ε * std (L.d.radius (L.slot i) j)
  p _ := std (L.d.pulse j)

variable (j : L.d.Reg) (ε : ℝˢ)

lemma board_s (i) : (L.board z j ε).s i = (L.slot i).slot ε := rfl
lemma board_d (i) : (L.board z j ε).d i = ε * std (L.d.radius (L.slot i) j) := rfl
lemma board_p (i) : (L.board z j ε).p i = std (L.d.pulse j) := rfl
lemma board_α (i) : (L.board z j ε).α i = std (L.d.alpha (L.slot i) j) / ε := by
  rw [Board.α, board_d, board_p, Recipe.alpha]
  standardize
  ring

variable {ε} {S : Set Nat.Primes}


lemma board_fair (leg : L.Legal S) (he : 0 < ε) : (L.board z j ε).Fair ε where
  freq i := by
    rw [board_s, Strip.slot_a]
    have h := (L.slot i).s_pos
    shadow_part ℝˢ at h
    trop
  broad i := by
    rw [board_s, Strip.slot_ell]
    have h := (L.slot i).pos
    shadow_part ℝˢ at h
    trop
  thickness i := by
    rw [board_s, Strip.slot_t _ he]
    have h := (L.slot i).amp_pos
    shadow_part ℝˢ at h
    trop
  apart _ _ := L.stamps_apart leg ε _ _
  radius i := by
    rw [board_d]
    have h := L.d.radius_pos (L.slot i) j
    shadow_part ℝˢ at h
    trop
  active i := by
    rw [board_p]
    have h := L.d.pulse_range j
    shadow_part ℝˢ at h
    trop


variable [PlaceAPI] {z}

/-- Baseline flags at origin, unmarked. -/
abbrev center (F : Cab z) (j : L.d.Reg) (ε : ℝˢ) : (L.board z j ε).Flags :=
  fun i => F.lamp ((L.slot i).slot ε) y₀

/-- Ideals, unmarked. -/
abbrev ideals (F : Cab z) (j : L.d.Run) (ε : ℝˢ) (χ : Window.Color) : (L.board z j ε).Flags :=
  fun i => F.ideal L.d (L.slot i) j ε χ

end OAI.NumberTheory.RankCircuits.Assembly.Layout
