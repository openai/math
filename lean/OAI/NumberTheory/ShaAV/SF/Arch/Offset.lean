module

public import OAI.NumberTheory.ShaAV.SF.Arch.Interface
public import OAI.NumberTheory.ShaFiniteness.Arch.Offset

/- Modified from ShaFiniteness.Arch.Offset; see also credits in ShaFiniteness. -/

/-!
# Offsets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas Op Stage Obj OAI.NumberTheory.HeckeWeil.AR ParamV

variable [FlagTheory.{1}]

namespace Jets

variable {u : ParamV} {D : ActDataV u} {s : ℝ}
    {S : Square D.script} (W : WorkshopV D s)

lemma WorkshopV.dist_offset (t : Tape S) [t.Register] (m n : ℕ) [NeZero m] [NeZero n] :
    dist (W.offset t m) (W.offset t n) ≤ r0 / m + r0 / n := by
  have hm : 0 ≤ r0 / m := by unfold r0 C0; positivity
  have hn : 0 ≤ r0 / n := by unfold r0 C0; positivity
  apply t.dist_offset_le (add_nonneg hm hn)
  unfold WorkshopV.label
  generalize W.probe = p
  standardize
  intro x
  simp only [Function.comp_apply]
  exact abs_le.mpr (by constructor <;>
    linarith [bucketStd_tilt_bounds m (p.get x), bucketStd_tilt_bounds n (p.get x)])

variable {W} {f : D.script.R}

omit [FlagTheory.{1}] in
lemma TriV.tilt (h : TriV W f) (n : ℕ) [NeZero n] {x y g} (hf : f.coeff x y g ≠ 0) :
    let b := W.label n
    ★(OAI.NumberTheory.ShaFiniteness.tilt n (b y) ≤ OAI.NumberTheory.ShaFiniteness.tilt n (b x)) := by
  have hp := h x y g hf
  unfold WorkshopV.label
  generalize W.probe = p at hp ⊢
  dsimp only
  standardize with hp
  exact tilt_strictAnti.antitone (bucketStd_mono hp)

lemma TriV.offset (h : TriV W f) (hf : f.Rat D.n) (t : Tape S) [t.Register]
    (n : ℕ) [NeZero n] :
    warp (t.act f) (W.offset t n) = W.offset t n :=
  warp_eq (t.specAction.stable_flag hf fun _ _ _ => h.tilt n)

end Jets
end OAI.NumberTheory.ShaFiniteness
