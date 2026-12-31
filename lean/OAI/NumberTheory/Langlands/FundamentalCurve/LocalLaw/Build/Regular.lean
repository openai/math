module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Flag
public import Mathlib.Topology.Algebra.Group.Order

/-!
# Regular families of cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Filter Topology
variable {L M : Type} [Lattice L] [Lattice M] [Ranked L] [Ranked M]
  {f g : ℝ → L}

structure Regular (f : ℝ → L) : Prop where
  mono : Monotone f
  right (t) : Tendsto (fun s => gap (f s) (f t)) (𝓝[>] t) (𝓝 0)

theorem Regular.at_le (h : Regular f) {x : L} {t} (k : ∀ s, t < s → x ≤ f s) :
    x ≤ f t := by
  apply gap_nonpos.mp
  apply ge_of_tendsto (h.right t)
  filter_upwards [self_mem_nhdsWithin] with s hs using gap_mono_left (k s hs) _

theorem Regular.const (x : L) : Regular (fun _ => x) :=
  ⟨monotone_const, fun _ => by simp⟩

theorem Regular.map (h : Regular f) (u : L → M) (c : ℝ)
    (b : ∀ x y, gap (u x) (u y) ≤ c * gap x y) : Regular (fun t => u (f t)) where
  mono := by
    intro t s ht
    apply gap_nonpos.mp
    exact (b _ _).trans_eq (by rw [gap_eq_zero.mpr (h.mono ht), mul_zero])
  right t := by
    have e := (h.right t).const_mul c
    rw [mul_zero] at e
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
      (fun _ => gap_nonneg ..) fun _ => b ..


theorem Regular.sup (h : Regular f) (k : Regular g) : Regular (fun t => f t ⊔ g t) where
  mono := fun _ _ a => sup_le_sup (h.mono a) (k.mono a)
  right t := by
    have e := (h.right t).add (k.right t)
    rw [add_zero] at e
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
      (fun _ => gap_nonneg ..) fun _ =>
      (le_add_of_nonneg_right (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)

theorem Regular.inf (h : Regular f) (k : Regular g) : Regular (fun t => f t ⊓ g t) where
  mono := fun _ _ a => inf_le_inf (h.mono a) (k.mono a)
  right t := by
    have e := (h.right t).add (k.right t)
    rw [add_zero] at e
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
      (fun _ => gap_nonneg ..) fun _ =>
      (le_add_of_nonneg_left (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)

variable {A : Ground} {v : ℝ → A.L}

theorem Flag.regular (x : Flag A) : Regular x.cut where
  mono := x.mono
  right t := by
    let := Ranked.metricSpace A.L
    have e : Tendsto x.cut (𝓝[>] t) (𝓝 (x.cut t)) :=
      (x.score.tendsto_ge_left (-t)).comp tendsto_neg_nhdsGT
    have k : Continuous (fun z => gap z (x.cut t)) :=
      continuous_gap.comp (continuous_id.prodMk continuous_const)
    simpa [Function.comp_def] using (k.tendsto _).comp e

structure FullCuts (v : ℝ → A.L) : Prop extends Regular v where
  bot : ∀ᶠ t in atBot, v t = ⊥
  top : ∀ᶠ t in atTop, v t = ⊤


def FullCuts.flag (h : FullCuts v) : Flag A where
  score := {
    ge := fun t => v (-t)
    ge_eq t := by
      refine le_antisymm (le_iInf₂ fun s hs => h.mono (neg_le_neg hs.le))
        (h.toRegular.at_le fun s hs => ?_)
      exact (iInf₂_le (-s) (show -s < t by linarith)).trans_eq (by simp)
    iSup_ge_eq_top := by
      obtain ⟨t,ht⟩ := h.top.exists
      exact top_unique (le_iSup_of_le (-t) (by simpa using ht.ge))
    iInf_ge_eq_bot := by
      obtain ⟨t,ht⟩ := h.bot.exists
      exact bot_unique (iInf_le_of_le (-t) (by simpa using ht.le)) }
  bounded := by
    obtain ⟨a,ha⟩ := h.top.exists
    obtain ⟨b,hb⟩ := h.bot.exists
    refine ⟨-a, -b, (Score.ge_eq_top _ _).mp (by simpa), fun t => ?_⟩
    rw [Score.ge_constant]
    split
    · exact le_top
    · exact (h.mono (show -t ≤ b by linarith)).trans_eq hb

@[simp] theorem FullCuts.cut (h : FullCuts v) (t) : h.flag.cut t = v t := congrArg v (neg_neg _)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
