module

public import OAI.NumberTheory.Langlands.Profile.Conv
public import OAI.NumberTheory.Langlands.Profile.TranslateCont
public import OAI.NumberTheory.Langlands.Profile.Zoom

/-!
# Limits of profiles controlled with all exponential weights
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Profile

open Set Filter _root_.MeasureTheory Function TimeGroup
open scoped NNReal ENNReal Topology Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {ι : Type*} {l : Filter ι}

/-- L¹ convergence with all exponential weights. -/
def WTendsto (u : ι → Profile G) (l : Filter ι) (f : Profile G) : Prop :=
  ∀ s, Tendsto (fun i ↦ (u i).weight s) l (𝓝 (f.weight s))

namespace WTendsto
variable {f g : Profile G} {u v : ι → Profile G}

theorem tendsto (h : WTendsto u l f) : Tendsto u l (𝓝 f) := by simpa using h 0

theorem const : WTendsto (fun _ ↦ f) l f := fun _ ↦ tendsto_const_nhds

theorem weight (h : WTendsto u l f) (s : ℝ) :
    WTendsto (fun i ↦ (u i).weight s) l (f.weight s) :=
  fun t ↦ by simpa using h (s + t)

theorem signal (h : WTendsto u l f) : WTendsto (fun i ↦ (u i).signal) l f.signal :=
  h.weight _

theorem profile (h : WTendsto u l f) : WTendsto (fun i ↦ (u i).profile) l f.profile :=
  h.weight _

theorem mass (h : WTendsto u l f) : Tendsto (fun i ↦ (u i).mass) l (𝓝 f.mass) :=
  (continuous_mass.tendsto _).comp h.tendsto

theorem moment (h : WTendsto u l f) : Tendsto (fun i ↦ (u i).moment) l (𝓝 f.moment) := by
  simpa only [moment_eq_mass_weight] using (h.weight 1).mass

theorem of_compact {K : Set (TimeGroup G)} (hK : IsCompact K) (h : Tendsto u l (𝓝 f))
    (hf : support f ⊆ K) (hu : ∀ᶠ i in l, support (u i) ⊆ K) :
    WTendsto u l f :=
  fun s ↦ (continuousOn_weight s hK f hf).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h, hu⟩)

theorem of_bound (h : Tendsto u l (𝓝 f)) {b : Profile G} (hf : f ≤ b) (hu : ∀ᶠ i in l, u i ≤ b) :
    WTendsto u l f := by
  have hs {p : Profile G} (hp : p ≤ b) : support p ⊆ tsupport b :=
    fun _ hx ↦ subset_tsupport _ (((p.nonneg_apply _).lt_of_ne (Ne.symm hx)).trans_le (hp _)).ne'
  exact of_compact b.hasCompactSupport h (hs hf) (hu.mono fun _ ↦ hs)

theorem of_dominated [l.IsCountablyGenerated] (b : Profile G)
    (h : ∀ᵐ x ∂kappa G, Tendsto (fun i ↦ u i x) l (𝓝 (f x)))
    (hb : ∀ᶠ i in l, u i ≤ b) : WTendsto u l f :=
  fun s ↦ tendsto_of_dominated (b.weight s) (h.mono fun _ hx ↦ hx.const_mul _)
    (hb.mono fun _ ↦ (weight_le_weight_iff ..).mpr)

theorem smul {a : ι → ℝ≥0} {c : ℝ≥0} (h : WTendsto u l f) (ha : Tendsto a l (𝓝 c)) :
    WTendsto (fun i ↦ a i • u i) l (c • f) :=
  fun s ↦ by simpa using ha.smul (h s)

theorem const_smul (h : WTendsto u l f) (c : ℝ≥0) :
    WTendsto (fun i ↦ c • u i) l (c • f) :=
  h.smul tendsto_const_nhds

theorem add (h : WTendsto u l f) (k : WTendsto v l g) :
    WTendsto (fun i ↦ u i + v i) l (f + g) :=
  fun s ↦ by simpa using (h s).add (k s)

theorem sum {α : Type*} {s : Finset α} {v : α → ι → Profile G} {g : α → Profile G}
    (h : ∀ i ∈ s, WTendsto (v i) l (g i)) :
    WTendsto (fun j ↦ ∑ i ∈ s, v i j) l (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (f := (0 : Profile G)) (l := l)
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    simpa only [Finset.sum_insert ha] using h.1.add (ih h.2)

theorem convolve [SecondCountableTopology G] (h : WTendsto u l f) (k : WTendsto v l g) :
    WTendsto (fun i ↦ (u i).convolve (v i)) l (f.convolve g) := by
  intro s
  simp only [weight_convolve]
  exact (continuous_convolve_map.tendsto _).comp ((h s).prodMk_nhds (k s))

theorem check (h : WTendsto u l f) : WTendsto (fun i ↦ (u i).check) l f.check := by
  intro s
  simp only [weight_check]
  exact (continuous_check.tendsto _).comp (h (-s))

theorem dual (h : WTendsto u l f) : WTendsto (fun i ↦ (u i).dual) l f.dual :=
  (h.weight 1).check

variable {z : ι → TimeGroup G} {y : TimeGroup G}

theorem left (h : WTendsto u l f) (hz : Tendsto z l (𝓝 y)) :
    WTendsto (fun i ↦ (u i).left (z i)) l (f.left y) := by
  intro s
  simp only [weight_left]
  have hc : Continuous (fun x : TimeGroup G ↦ (Real.exp (s * x.1.toAdd)).toNNReal) := by fun_prop
  exact ((hc.tendsto _).comp hz).smul
    ((continuous_left_joint.tendsto _).comp ((h s).prodMk_nhds hz))

theorem zoom (h : WTendsto u l f) (hz : Tendsto z l (𝓝 y)) :
    WTendsto (fun i ↦ (u i).zoom (z i)) l (f.zoom y) := by
  let c (x : TimeGroup G) : ℝ≥0 := ⟨(scale x)⁻¹, inv_nonneg.mpr (scale_pos x).le⟩
  have hc : Continuous c :=
    (continuous_scale.inv₀ scale_ne_zero).subtype_mk _
  exact (h.left hz).smul ((hc.tendsto _).comp hz)

end WTendsto

omit [CompactSpace G] in
theorem bdd_left_compact [T2Space G] (f : Profile G) {K : Set (TimeGroup G)} (hK : IsCompact K) :
    ∃ b : Profile G, ∀ z ∈ K, f.left z ≤ b := by
  obtain ⟨C, hC, h⟩ := f.isSignal.bdd_pos
  have hc := hK.mul f.hasCompactSupport
  refine ⟨strip hc.measurableSet (by simpa [hc.isClosed.closure_eq]) ⟨C, hC.le⟩, fun z hz x ↦ ?_⟩
  by_cases hx : f.left z x = 0
  · rw [hx]; exact nonneg_apply _ _
  have hx' : x ∈ K * tsupport f := ⟨_, hz, _, subset_tsupport f hx, mul_inv_cancel_left z x⟩
  erw [coe_strip, indicator_of_mem hx']
  simpa only [norm_apply] using! h (z⁻¹ * x)

omit [CompactSpace G] in
theorem bdd_zoom_compact [T2Space G] (f : Profile G) {K : Set (TimeGroup G)} (hK : IsCompact K) :
    ∃ b : Profile G, ∀ z ∈ K, f.zoom z ≤ b := by
  obtain ⟨b, hb⟩ := bdd_left_compact f hK
  obtain ⟨C, hC⟩ := hK.bddAbove_image
    (continuous_scale.inv₀ scale_ne_zero).continuousOn
  refine ⟨C.toNNReal • b, fun z hz x ↦ ?_⟩
  exact mul_le_mul ((hC (mem_image_of_mem _ hz)).trans (le_max_left C (0 : ℝ))) (hb z hz x)
    ((f.left z).nonneg x) C.toNNReal.coe_nonneg

/-- Sequential lower semicontinuity for weighted convergence. -/
def WLowerSemicontinuous (E : Profile G → ℝ≥0∞) : Prop :=
  ∀ ⦃f⦄ ⦃u : ℕ → Profile G⦄, WTendsto u atTop f → ∀ a < E f, ∀ᶠ n in atTop, a < E (u n)

variable {E : Profile G → ℝ≥0∞}

theorem WLowerSemicontinuous.le_liminf (h : WLowerSemicontinuous E) {f} {u : ℕ → Profile G}
    (hu : WTendsto u atTop f) : E f ≤ liminf (fun n ↦ E (u n)) atTop :=
  le_of_forall_lt_imp_le_of_dense fun a ha ↦ le_liminf_of_le (h := (h hu a ha).mono fun _ hx ↦ hx.le)

theorem WLowerSemicontinuous.le (h : WLowerSemicontinuous E) {f} {u : ℕ → Profile G}
    (hu : WTendsto u atTop f) {b : ℕ → ℝ≥0∞} {a} (hb : Tendsto b atTop (𝓝 a))
    (hub : ∀ᶠ n in atTop, E (u n) ≤ b n) : E f ≤ a := by
  by_contra! hlt
  obtain ⟨c, hc, hc'⟩ := exists_between hlt
  obtain ⟨n, hn, hn', hn''⟩ :=
    (hub.and ((h hu c hc').and (hb.eventually (gt_mem_nhds hc)))).exists
  exact (hn'.trans_le hn).asymm hn''

theorem WLowerSemicontinuous.comp (h : WLowerSemicontinuous E)
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {u : X → Profile G}
    (hu : ∀ x, WTendsto u (𝓝 x) (u x)) :
    LowerSemicontinuous (fun x ↦ E (u x)) := by
  intro x a ha
  rw [eventually_iff_seq_eventually]
  intro y hy
  exact h (u := fun n ↦ u (y n)) (fun s ↦ (hu x s).comp hy) a ha

theorem WLowerSemicontinuous.congr (h : WLowerSemicontinuous E) {f g : Profile G}
    (hfg : dist f g = 0) : E f = E g := by
  have hl {f g : Profile G} (he : dist f g = 0) : E f ≤ E g := by
    refine h.le (u := fun _ ↦ g)
      (WTendsto.of_bound ?_ (le_sup_left (b := g)) (.of_forall fun _ ↦ le_sup_right))
      tendsto_const_nhds (.of_forall fun _ ↦ le_rfl)
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_comm g, he] using tendsto_const_nhds (x := (0 : ℝ))
  exact le_antisymm (hl hfg) (hl (by rwa [dist_comm]))

end OAI.NumberTheory.Langlands.Profile
