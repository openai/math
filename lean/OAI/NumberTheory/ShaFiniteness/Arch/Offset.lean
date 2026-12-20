module

public import OAI.NumberTheory.ShaFiniteness.Arch.Interface
public import OAI.NumberTheory.ShaFiniteness.Direct.Contain

/-!
# Offsets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC NSA Pas Op Stage Obj OAI.NumberTheory.HeckeWeil.AR Param

variable [FlagTheory.{1}]

namespace Tape

variable {D : Script} {S : Square D} (t : Tape S) [t.Register]

lemma rate_cut : rate (F t.Cut) = 1 :=
  (rate_F t.Cut).trans t.total_cut

lemma dist_offset_le {ι κ : Type} [Fintype ι] [Fintype κ]
    {b : D.S ⟶ᵢ fixed ι} {b' : D.S ⟶ᵢ fixed κ} {a : ι → ℝ} {a' : κ → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hp : ∀ x : D.S, ★(|a (b x) - a' (b' x)| ≤ c)) :
    dist (t.offset b a) (t.offset b' a') ≤ c := by
  refine (dist_le_of_shift hc ?_ ?_).trans_eq ?_
  · apply t.specAction.flag_le_shift
    standardize with hp
    intro x; linarith [(abs_le.mp (hp x)).2]
  · apply t.specAction.flag_le_shift
    standardize with hp
    intro x; linarith [(abs_le.mp (hp x)).1]
  · simp [t.rate_cut]

end Tape

namespace Jets

variable {E : Geo} {u : Param} {D : ActData E u} {s : ℝ}
    {S : Square D.script} (W : Workshop D s)

lemma Workshop.dist_offset (t : Tape S) [t.Register] (m n : ℕ) [NeZero m] [NeZero n] :
    dist (W.offset t m) (W.offset t n) ≤ r0 / m + r0 / n := by
  have hm : 0 ≤ r0 / m := by unfold r0 C0; positivity
  have hn : 0 ≤ r0 / n := by unfold r0 C0; positivity
  apply t.dist_offset_le (add_nonneg hm hn)
  unfold Workshop.label
  generalize W.probe = p
  standardize
  intro x
  simp only [Function.comp_apply]
  exact abs_le.mpr (by constructor <;>
    linarith [bucketStd_tilt_bounds m (p.get x), bucketStd_tilt_bounds n (p.get x)])

variable {W} {f : D.script.R}

omit [FlagTheory.{1}] in
lemma Tri.tilt (h : Tri W f) (n : ℕ) [NeZero n] {x y g} (hf : f.coeff x y g ≠ 0) :
    let b := W.label n
    ★(OAI.NumberTheory.ShaFiniteness.tilt n (b y) ≤ OAI.NumberTheory.ShaFiniteness.tilt n (b x)) := by
  have hp := h x y g hf
  unfold Workshop.label
  generalize W.probe = p at hp ⊢
  dsimp only
  standardize with hp
  exact tilt_strictAnti.antitone (bucketStd_mono hp)

lemma Tri.offset (h : Tri W f) (hf : f.Rat D.n) (t : Tape S) [t.Register]
    (n : ℕ) [NeZero n] :
    warp (t.act f) (W.offset t n) = W.offset t n :=
  warp_eq (t.specAction.stable_flag hf fun _ _ _ => h.tilt n)

end Jets
end OAI.NumberTheory.ShaFiniteness
