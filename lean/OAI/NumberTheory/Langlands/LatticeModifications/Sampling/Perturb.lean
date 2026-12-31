module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Clip
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Drift

/-! Curvature transfer through perturbations in the drift limit.
Application to weak superharmonic functions on curves. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Set Filter Topology

variable {T : Type*} [TopologicalSpace T]

/-- Compact-test criterion for a class of bounded, lsc real functions.
One can approximate any low value while respecting any lower bound on a
compact set. -/
def CompactCriterion (W : (T → ℝ) → Prop) : Prop :=
  ∀ v : T → ℝ, LowerSemicontinuous v → (∃ M : ℝ, (∀ t, |v t| ≤ M) ∧
    ∀ t a, v t < a →
    ∀ C, IsCompact C → ∀ b : T → ℝ, UpperSemicontinuousOn b C → (∀ s ∈ C, b s < v s) →
    ∃ w, W w ∧ (∀ s, |w s| ≤ M) ∧ w t < a ∧ ∀ s ∈ C, b s < w s) → W v

namespace Drift

variable {I X : Type*} {Y : I → Type*} {U : UFrame I}
  (D : Drift U X Y) (f : T → X) (u : ∀ i, Y i → ℝ)
  (c : T → ℝ) (W : (T → ℝ) → Prop)

/-- The arc can be perturbed to hit every nearby point, securing approximate
superharmonicity and a lower bound (after the curvature correction). -/
def Perturbs (m : ℝ) : Prop :=
  ∀ t d, ∀ ε > 0, ∃ h, ∀ᶠ i in U.f, ∀ y : Y i, D.near h (f t) y →
    ∃ g : T → Y i, g t = y ∧ (∀ s, D.near d (f s) (g s)) ∧
      ∃ w, W w ∧ (∀ s, m ≤ u i (g s) - c s) ∧ ∀ s, |u i (g s) - c s - w s| ≤ ε

variable {D f u c W} {m : ℝ}

omit [TopologicalSpace T] in
lemma Perturbs.lb (hp : D.Perturbs f u c W m) (t : T) :
    m ≤ D.low u (f t) - ↑(c t) := by
  rw [EReal.le_sub_iff_add_le (by simp) (by simp), ← EReal.coe_add]
  obtain ⟨h,hh⟩ := hp t 0 1 one_pos
  refine Secure.le_low ⟨h,hh.mono ?_⟩
  intro i hi y hy
  obtain ⟨g,rfl,-,w,-,lb,-⟩ := hi y hy
  exact add_le_of_le_sub_right (lb t)

omit [TopologicalSpace T] in
lemma Perturbs.not_bot (hp : D.Perturbs f u c W m) (t : T) :
    D.low u (f t) - ↑(c t) ≠ ⊥ :=
  ((EReal.bot_lt_coe _).trans_le (hp.lb t)).ne'

lemma Stable.lsc_sub (hf : D.Stable f) (hc : Continuous c) :
    LowerSemicontinuous (fun t => D.low u (f t) - ↑(c t)) := by
  intro t a ha
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real ha
  have hb'' := (EReal.lt_sub_iff_add_lt (by simp) (by simp)).mp
    (show (b:EReal) < D.low u (f t) - ↑(c t) from hb')
  rw [← EReal.coe_add] at hb''
  obtain ⟨z,hz,hz'⟩ := EReal.exists_between_coe_real hb''
  have ev : ∀ᶠ s in 𝓝 t, b + c s < z :=
    (continuous_const.add hc).continuousAt.eventually
      (gt_mem_nhds (EReal.coe_lt_coe_iff.mp hz))
  filter_upwards [ev,hf.low_lsc u t z hz'] with s hs hs'
  refine hb.trans ?_
  rw [EReal.lt_sub_iff_add_lt (by simp) (by simp), ← EReal.coe_add]
  exact (EReal.coe_lt_coe_iff.mpr hs).trans hs'

private lemma eabs {m M y : ℝ} (h₁ : min M (m-1) ≤ y) (h₂ : y ≤ M) :
    |y| ≤ max |M| |m-1| := by
  rw [abs_le]
  exact ⟨le_trans (le_min (by grind) (by grind)) h₁, by grind⟩

/-- Perturbation implies superharmonicity persists. -/
theorem Perturbs.transfer (hp : D.Perturbs f u c W m)
    (hf : D.Stable f) (hc : Continuous c)
    (criterion : CompactCriterion W)
    (const : ∀ a, W (fun _ => a))
    (clip' : ∀ w, W w → ∀ a, W (fun t => min a (w t)))
    (M : ℝ) : W (fun t => clip M (D.low u (f t) - ↑(c t))) := by
  refine criterion _ (lsc_clip (hf.lsc_sub hc) hp.not_bot M) ⟨max |M| |m-1|,?_,?_⟩
  · intro t
    refine eabs ((le_clip (hp.not_bot _)).mpr ⟨min_le_left .., ?_⟩) (clip_le (hp.not_bot _))
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (hp.lb t)
    exact min_le_of_right_le (by linarith)
  intro t a ht C hC b hb hb'
  have hbM (s) (hs : s ∈ C) : b s < M :=
    (hb' s hs).trans_le (clip_le (hp.not_bot _))
  rcases (clip_lt (hp.not_bot _)).mp ht with hl|hl
  · exact ⟨_,const M,fun _ => le_max_left ..,hl,hbM⟩
  obtain ⟨z,hz,hz'⟩ := EReal.exists_between_coe_real hl
  rw [← not_le, EReal.le_sub_iff_add_le (by simp) (by simp), not_le, ← EReal.coe_add] at hz
  have high (s) (hs : s ∈ C) : ↑(b s + c s) < D.low u (f s) := by
    rw [EReal.coe_add, ← EReal.lt_sub_iff_add_lt (by simp) (by simp)]
    exact ((lt_clip (hp.not_bot _)).mp (hb' s hs)).2
  obtain ⟨ε,hε,d,hd⟩ := hf.low_compact hC _
    (hb.add hc.continuousOn.upperSemicontinuousOn) high
  obtain ⟨δ,hδ,hδ1,hδa,hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < a-z ∧ δ < ε := by
    simpa only [lt_min_iff] using exists_between
      (lt_min one_pos (lt_min (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hz')) hε))
  obtain ⟨k,hk⟩ := hp t d δ hδ
  obtain ⟨i,⟨hi,hj⟩,y,hy,hy'⟩ := ((hd.and hk).and (witness hz k)).exists
  obtain ⟨g,rfl,hg,w,hw,lb,err⟩ := hj y hy
  refine ⟨_,clip' w hw M,fun s => ?_, min_lt_of_right_lt ?_, fun s hs => lt_min (hbM s hs) ?_⟩
  · exact eabs (min_le_min le_rfl (by linarith only [hδ1, (abs_le.mp (err s)).2, lb s])) (min_le_left ..)
  · linarith only [hδa,hy', (abs_le.mp (err t)).1]
  · linarith only [hδε,hi s hs _ (hg s), (abs_le.mp (err s)).2]

end Drift
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
