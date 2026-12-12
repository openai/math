module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ExpectedVolume
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ProductFrames
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.BinaryTag

/-!
# Finite lower bound for matched switches

Like Conjecture.Template.Repeat.Bridge; now applying the mean estimate
directly on the small switch, then freely choosing other bins at
the usual cost. Both local settings. Integration bona fide at the
single volume level (no truncations).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open ExactCosts EmbeddingLaw Arith MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice
open GHZ (Tile Bin)
open SectorLimits (FiniteEdge)

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {S : Set RPlace}
variable {X : Type} {p q : Tile X}

lemma Labelled.integral (h : Labelled p) (i j) : IsIntegral ℤ (p.gen.mat i j) := by
  classical
  obtain ⟨e,h⟩ := h.label
  rw [h,probe_apply]
  split
  · exact isIntegral_one
  · exact isIntegral_zero

variable [Fintype X]

lemma Labelled.card_bit (h : Labelled p) {r : PortLayout}
    (e : r.port ≃ p.gen.portLayout.port) (he : r.net.Local p.gen.portLayout.net e) (y : ℝ) :
    Fintype.card (bit e he y).dst.port = 2 * Fintype.card X := by
  obtain ⟨f,-⟩ := h.label
  change Fintype.card (_ × Bool) = _
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_congr f,mul_comm]

lemma Labelled.compact_bin (hp : Labelled p) (h : colors p = colors q) :
    ∃ a : Bin p.gen.portLayout q.gen.portLayout, a.dst.rad ≤ p.rad ∧
      Fintype.card a.dst.port ≤ 2 * Fintype.card X := by
  obtain ⟨e,he⟩ := local_of_color h.symm
  refine ⟨bit e he 0, (Bin.rad_trim ..).trans ?_, ?_⟩
  · rw [abs_zero, max_eq_left p.gen.portLayout.rad_nonneg]
    exact le_rfl
  · exact (hp.card_bit ..).le

variable [Nonempty X] [FiniteEdge]
variable (a : Bin p.gen.portLayout q.gen.portLayout) (d : Side) (s : ℝ) (D : Roof K S)

lemma ice_retune [PresentationLaws] (hp : InMat ⊥ p.gen.mat) (hq : InMat ⊥ q.gen.mat)
    (b : Bin p.gen.portLayout q.gen.portLayout) :
    a.ice p q s D.bench.z d - b.ice p q s D.bench.z d ≤ 8 * max a.dst.rad b.dst.rad := by
  obtain ⟨l⟩ := (FiniteEdge.icicle.panorama D).scope (.full K)
  have cold c :
      Tendsto (fun i => ask p q c d s Mount.std (l.sample i).2) l.U
        (𝓝 (c.ice p q s D.bench.z d)) := by
    simp_rw [ask_heat c d s Mount.std hp hq]
    exact (FiniteEdge.arithmetic D _ (inMat_bin hp hq c) _ (c.isScore ..)).simultaneous l d
  set R := max a.dst.rad b.dst.rad
  rw [show 8*R = 4*(2*R+0) by ring]
  exact le_of_tendsto_of_tendsto' ((cold a).sub (cold b))
    ((l.dying.const_add _).const_mul _) fun i =>
      le_of_abs_le (bid_retag p q a b s (Mount.std.wheel (l.sample i).2 d))

variable {v : RPlace} (hv : v ∈ S) (m : Mount v) {t : ℝ} (ht : 0 < t)

lemma mean_compact (hp : Labelled p) (hq : Labelled q)
    (hc : Fintype.card a.dst.port ≤ 2 * Fintype.card X)
    {g} (hg : 0 < g) :
    a.ice p q s D.bench.z d - 8*(g+t) - t^2 * Real.log (Fintype.card X) / g ≤
      mean p q a d s m D hv ht := by
  rw [mean,ask_heat _ _ _ _ hp.rat hq.rat]
  apply (FiniteEdge.arithmetic D _ (inMat_bin hp.rat hq.rat a) _ (a.isScore ..)).lower
    ?_ ?_ hc d hv hg ht
  · rw [Bin.eu_sq,(hp.gleam .arch).eu,(hq.gleam .arch).eu,two_mul]
  · exact entries_bin (P := IsIntegral ℤ) isIntegral_zero hp.integral hq.integral a

variable [PresentationLaws]

lemma price_tag (hp : Labelled p) (hq : Labelled q) (h : colors p = colors q) :
    BoundedSwitchPrice p q a d s m D hv ht where
  measurable := ask_measurable a d s m hp.rat hq.rat
  bounded := ask_bound a d s m hp.rat hq.rat
  integrable hf μ _ := ask_integrable a d s m hp.rat hq.rat hf μ
  mount Q m' := by
    rw [ask_heat _ _ _ _ hp.rat hq.rat,ask_heat _ _ _ _ hp.rat hq.rat]
  nonneg := ask_nonneg a d s m (hp.gleam _)
  lower hg := by
    obtain ⟨b,hr,hc⟩ := hp.compact_bin h
    have cold := ice_retune a d s D hp.rat hq.rat b
    have warm := mean_retune b d s m hp.rat hq.rat D hv ht a
    rw [max_comm] at warm
    have e : max a.dst.rad b.dst.rad ≤ max a.dst.rad p.rad := max_le_max le_rfl hr
    linear_combination cold + warm + mean_compact b d s D hv m ht hp hq hc hg + 16*e

omit [PresentationLaws] [FiniteEdge] in
lemma price_lower (tag : BoundedSwitchPrice p q a d s m D hv ht)
    {k r : ℝ} (hr : 0 < r) (hk : t ≤ k*r) :
    a.ice p q s D.bench.z d ≤
      (mean p q a d s m D hv ht + 9*k*Real.sqrt (r^2 * Real.log (Fintype.card X))) +
      (20*t + 16 * max a.dst.rad p.rad) := by
  set z := Real.sqrt (Real.log (Fintype.card X))
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have g : 0 < t*z+t := by positivity
  have e := tag.lower g
  have f : t^2 * Real.log (Fintype.card X) / (t*z+t) ≤ t*z := by
    rw [div_le_iff₀ g]
    have eq : z^2 = Real.log (Fintype.card X) :=
      Real.sq_sqrt (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
    rw [← eq, ← mul_pow, sq, mul_add]
    exact le_add_of_nonneg_right (by positivity)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
  linear_combination e + f + (9*z)*hk

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
