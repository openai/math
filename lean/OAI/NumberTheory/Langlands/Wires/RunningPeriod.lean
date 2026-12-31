module

public import OAI.NumberTheory.Langlands.Wires.Running.Active
public import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.Reach
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Periods, whiskering -/

namespace OAI.NumberTheory.Langlands.Wires

open Depths
open scoped Ac

universe u
variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
    {W : Wires N C} {X Y : N} {d t : ℝ} {f : W.Mat X Y}


public lemma reaches_iff_crk (hd : max t 0 < d) :
    W.Reaches f t ↔ W.crk d f - W.crk t f = (max d 0 - max t 0) * W.rank Y := by
  have htd : t ≤ d := (le_max_left ..).trans hd.le
  refine ⟨fun h => h.crk_sub htd, fun h => W.reaches_of hd ?_⟩
  rw [D_le_iff, ← len_h_eq_iff, W.h_coker f htd]
  have := (len C).add (W.coeff f d).range.short
  rw [W.len_eval] at this
  change _ = W.crk d f + _ at this
  linarith only [this, h]

variable [Tensor N] {S : Store} (r : W.Running S)

public lemma Running.crk_wr (d : ℝ) (f : W.Mat X Y) (Z : N) :
    W.crk d (r.active.wr f Z) = W.crk d f * W.rank Z := by
  rw [crk, r.coeff_wr, r.rk_wr]
  rfl

public lemma Running.crk_wl (d : ℝ) (Z : N) (f : W.Mat X Y) :
    W.crk d (r.active.wl Z f) = W.rank Z * W.crk d f := by
  rw [crk, r.coeff_wl, Active.wl,
    Length.rk_epic_seq, Length.rk_seq_monic, r.rk_wr, mul_comm]
  · rfl
  · exact ((W.eval d).iso (tBraid Z Y).symm).hom_monic
  · exact ((W.eval d).iso (tBraid Z X)).hom_epic

public lemma Reaches.wr (h : W.Reaches f t) (Z : N) : W.Reaches (r.active.wr f Z) t := by
  obtain ⟨d, hd⟩ := exists_gt (max t 0)
  rw [reaches_iff_crk hd, r.crk_wr, r.crk_wr, r.rank_tensor, ← sub_mul,
    (reaches_iff_crk hd).mp h, mul_assoc]

public lemma Reaches.wl (h : W.Reaches f t) (Z : N) : W.Reaches (r.active.wl Z f) t := by
  obtain ⟨d, hd⟩ := exists_gt (max t 0)
  rw [reaches_iff_crk hd, r.crk_wl, r.crk_wl, r.rank_tensor, ← mul_sub,
    (reaches_iff_crk hd).mp h, mul_left_comm]

public lemma Delay.wr (h : W.Delay f t) (Z : N) : W.Delay (r.active.wr f Z) t := by
  rw [Delay, r.coeff_wr, h, Active.wr_zero]

public lemma Delay.wl (h : W.Delay f t) (Z : N) : W.Delay (r.active.wl Z f) t := by
  rw [Delay, r.coeff_wl, h, Active.wl_zero]

public lemma Period.wr (h : W.Period f t) (Z : N) : W.Period (r.active.wr f Z) t :=
  ⟨by rw [r.rank_tensor, r.rank_tensor, h.rank], h.delay.wr r Z, h.reaches.wr r Z⟩

public lemma Period.wl (h : W.Period f t) (Z : N) : W.Period (r.active.wl Z f) t :=
  ⟨by rw [r.rank_tensor, r.rank_tensor, h.rank], h.delay.wl r Z, h.reaches.wl r Z⟩

end OAI.NumberTheory.Langlands.Wires
