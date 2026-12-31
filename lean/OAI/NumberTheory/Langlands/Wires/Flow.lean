module

public import OAI.NumberTheory.Langlands.Wires.Up
public import OAI.NumberTheory.Langlands.Length.ProfileDefs
import OAI.NumberTheory.Langlands.Reach
import OAI.NumberTheory.Langlands.Length.Defect

/-!
# Flat cuts restricting along width
-/

public section
namespace OAI.NumberTheory.Langlands.Wires
open scoped Ac
open Depths
universe u
section
variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C] (W : Wires N C)
  {X : N} {d : ℝ} (S : Sb (W.eval d X))

lemma flat_iff_sb_down (hd : d / 2 ≤ d) :
    (len C).Flat d S.obj ↔
      (len C).sb ((W.down hd _).push S) = (len C).sb S / 2 := by
  have := W.balanced
  rw [sb_down, Length.sb_D, (len C).flat_iff_crooked ((W.killed_eval d _).sub _),
    Length.crooked, show d - d / 2 = d / 2 by ring]
  change _ ↔ _ = (len C) S.obj / 2
  constructor <;> intro <;> linarith

lemma flat_of_push_down (S : ∀ c, Sb (W.eval c X))
    (compatible : ∀ {c d} (h : c ≤ d), (W.down h X).push (S d) = S c)
    (r : ℝ) (size : ∀ d, (len C).sb (S d) = r * max d 0) (d : ℝ) :
    (len C).Flat d (S d).obj := by
  have := W.balanced
  obtain hd | hd := le_total 0 d
  · rw [W.flat_iff_sb_down (S d) (by linarith), compatible, size, size,
      max_eq_left hd, max_eq_left (by positivity : 0 ≤ d / 2)]
    ring
  · have h := (W.killed_eval d _).sub (S d)
    exact ((len C).flat_iff_crooked h).2 ((len C).crooked_nonpos_arg h (by linarith))

end
variable {N C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] (W : Wires N C)
  {X : N} {c d : ℝ} (S : Sb (W.eval d X))

lemma push_down_eq_pull_up (hf : (len C).Flat d S.obj) (le : c ≤ d) :
    (W.down le X).push S = (W.up le X).pull S := by
  have := W.balanced
  suffices (W.up le X).push ((W.down le X).push S) =
      (W.up le X).push ((W.up le X).pull S) from by
    simpa only [(W.up_monic le X).pull_push] using congrArg (W.up le X).pull this
  have g : (tau (d-c) _).push S = S.incl.push (D (d-c) S.obj) := by
    rw [← tau_range, ← Mor.range_seq, tau_nat, Mor.range_seq, Sb.range_incl]
  rw [← Mor.seq_push, W.down_up, Mor.push_pull, W.up_range, g,
    hf.D_eq (len_faithful _), sub_sub_cancel, ← pull_K c S.incl_monic,
    Mor.push_pull, Sb.range_incl, inf_comm]

end OAI.NumberTheory.Langlands.Wires
