module

public import OAI.NumberTheory.ShaFiniteness.Flags.Lives
public import OAI.NumberTheory.ShaFiniteness.Flags.Calculus
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
## Rescoring by a continuous increasing function

Define by levels on capped flags. On a maximal flat this operation
computes exactly the corresponding pointwise operation on scores.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Set Filter Topology

variable {X : Type*} [Flags X] {x : X} {f : ℝ → ℝ}

/-- Rescore by applying f. Intended for monotone continuous f on a bounded flag. -/
def rescore (f : ℝ → ℝ) (x : X) : X :=
  assemble X fun t => ⨅ s, ⨅ (_ : f s < t), cut x s

theorem cut_rescore (hf : Monotone f) (hx : Capped x) (t : ℝ) :
    cut (rescore f x) t = ⨅ s, ⨅ (_ : f s < t), cut x s := by
  obtain ⟨a, b, hx⟩ := hx
  let g (t : ℝ) := ⨅ s, ⨅ (_ : f s < t), cut x s
  have hle {s t : ℝ} (h : f s < t) : g t ≤ cut x s := by
    exact iInf₂_le (κ := fun u => f u < t) _ h
  have hg : Antitone g := fun _ _ h =>
    le_iInf₂ (fun _ hs => hle (lt_of_lt_of_le hs h))
  refine congrFun (cut_assemble (isFil_bounded g hg ?_ (f a) (f (b+1)) ?_ ?_)) t
  · intro u
    have e : (⨅ s : Iio u, g s) = g u := by
      refine le_antisymm (le_iInf₂ fun r hr => ?_) (le_iInf (fun s => hg s.property.le))
      obtain ⟨v, hv, hv'⟩ := exists_between hr
      exact iInf_le_of_le ⟨v, hv'⟩ (hle hv)
    rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, ← e]
    exact (tendsto_comp_coe_Iio_atTop (.of_dense _)).mp (tendsto_atTop_iInf (fun _ _ h => hg h))
  · intro t ht
    refine top_unique (le_iInf₂ (fun r hr => ?_))
    exact (InCap.cut_top hx (hf.reflect_lt (hr.trans_le ht)).le).ge
  · intro t ht
    exact bot_unique ((hle ht).trans (InCap.cut_bot hx (lt_add_one b)).le)

lemma Lives.rescore {D} (hl : Lives D x) (hf : Monotone f) (hx : Capped x) :
    Lives D (rescore f x) := by
  intro t
  rw [cut_rescore hf hx]
  exact D.iInf_mem (fun _ => D.iInf_mem (fun _ => hl _))

lemma rescore_mono (hf : Monotone f) {y : X} (hx : Capped x) (hy : Capped y) (h : x ≤ y) :
    rescore f x ≤ rescore f y := by
  refine le_iff_cut.mpr (fun t => ?_)
  rw [cut_rescore hf hx, cut_rescore hf hy]
  exact iInf_mono (fun _ => iInf_mono (fun _ => cut_mono h _))

end OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.HeckeWeil.AR
open MeasureTheory Set Filter OAI.NumberTheory.ShaFiniteness

variable {X : Type*} [Flags X] {x y : X} {f : ℝ → ℝ}
  {S : Set X} {μ : Measure (X → ℝ)} {c : ℝ}

lemma MaxFlat.rescore_mem (hs : MaxFlat S) (hf : Monotone f) (h : x ∈ S) (hx : Capped x) :
    rescore f x ∈ S :=
  hs.of_cuts ((show Lives hs.lattice x from hs.cut_mem h).rescore hf hx)

lemma ScoreLaw.ae_mono_cut (m : ScoreLaw S μ c) (hs : MaxFlat S)
    (hx : x ∈ S) (hy : y ∈ S) {a b : ℝ} (h : cut x a ≤ cut y b) :
    ∀ᵐ ω ∂μ, a ≤ ω x → b ≤ ω y :=
  (m.seen_cut hx a).ge.trans
    ((m.seen_mono (hs.cut_mem hx _) (hs.cut_mem hy _) h).trans (m.seen_cut hy b).le)

open Topology in
lemma ScoreLaw.ae_rescore (m : ScoreLaw S μ c) (hs : MaxFlat S)
    (hf : Monotone f) (hc : Continuous f) (h : x ∈ S) (hx : Capped x) :
    ∀ᵐ ω ∂μ, ω (rescore f x) = f (ω x) := by
  let y := rescore f x
  have hy : y ∈ S := hs.rescore_mem hf h hx
  have lo : ∀ᵐ ω ∂μ, ∀ q : ℚ, (q : ℝ) ≤ ω x → f q ≤ ω y := by
    refine ae_all_iff.mpr (fun q => m.ae_mono_cut hs h hy ?_)
    rw [show y = rescore f x from rfl, cut_rescore hf hx]
    exact le_iInf₂ (fun _ hq => antitone_cut x (hf.reflect_lt hq).le)
  have hi : ∀ᵐ ω ∂μ, ∀ q r : ℚ, f q < r → (r : ℝ) ≤ ω y → (q : ℝ) ≤ ω x := by
    refine ae_all_iff.mpr (fun q => ae_all_iff.mpr (fun r => ae_all_iff.mpr
      (fun hr => m.ae_mono_cut hs hy h ?_)))
    rw [show y = rescore f x from rfl, cut_rescore hf hx]
    exact iInf₂_le (κ := fun u => f u < r) _ hr
  filter_upwards [lo, hi] with ω h₁ h₂
  apply le_antisymm
  · refine ge_of_tendsto ((hc.tendsto (ω x)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (ω x)))) (mem_of_superset self_mem_nhdsWithin ?_)
    intro t ht
    obtain ⟨q, hq, hqt⟩ := exists_rat_btwn (mem_Ioi.mp ht)
    change ω y ≤ f t
    by_contra! hh
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hh
    exact hq.not_ge (h₂ q r ((hf hqt.le).trans_lt hr) hr'.le)
  · refine le_of_tendsto ((hc.tendsto (ω x)).mono_left
      (nhdsWithin_le_nhds (s := Iio (ω x)))) (mem_of_superset self_mem_nhdsWithin ?_)
    intro t ht
    obtain ⟨q, htq, hq⟩ := exists_rat_btwn (mem_Iio.mp ht)
    exact (hf htq.le).trans (h₁ q hq.le)

end OAI.NumberTheory.HeckeWeil.AR
