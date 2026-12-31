module

public import OAI.NumberTheory.Langlands.Wires.Up
public import OAI.NumberTheory.Langlands.Length.Sec
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.DepthCuts

/-!
Normalized kernel length decreases with aperture. This elementary
depth inequality allows the mist term recording literal excess to
be charged at a single (short) aperture.
-/

public section

namespace OAI.NumberTheory.Langlands.Wires

open Depths
open scoped Ac

variable {N C : Ac} [Abel C] [TauDepth C] [Measured C]
variable (W : Wires N C) {X Y : N} {s t : ℝ}

theorem up_length (p : Sb (W.eval t X)) (h : s ≤ t) :
    (len C).sb ((W.up h X).pull p) = (len C).h p.obj s := by
  rw [← (len C).sb_push_monic (W.up_monic h X), Mor.push_pull, W.up_range]
  have := (len C).balanced_of_tau
  rw [← (len C).sb_K, ← pull_K _ p.incl_monic,
    ← (len C).sb_push_monic p.incl_monic (p.incl.pull _),Mor.push_pull,p.range_incl,inf_comm]

theorem up_length_div (p : Sb (W.eval t X)) (g : 0 < s) (h : s ≤ t) :
    (len C).sb p / t ≤ (len C).sb ((W.up h X).pull p) / s := by
  have := (len C).balanced_of_tau
  rw [W.up_length]
  simpa only [Length.sec,Length.h_zero,(len C).h_killed ((W.killed_eval _ _).sub p),sub_zero]
    using! (len C).sec_anti_right p.obj le_rfl g h

theorem coeff_ker_div (f : W.Mat X Y) (g : 0 < s) (h : s ≤ t) :
    (len C).sb (W.coeff f t).ker / t ≤ (len C).sb (W.coeff f s).ker / s := by
  have q := W.up_length_div (W.coeff f t).ker g h
  rwa [← Mor.ker_seq, W.up_coeff, (W.up_monic h Y).ker_seq] at q

end OAI.NumberTheory.Langlands.Wires
