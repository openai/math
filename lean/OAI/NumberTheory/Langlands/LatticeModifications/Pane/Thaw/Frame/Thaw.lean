module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Fence

/-!
# Getting full pressure by thawing from lattice minors

New extension step for the manuscript contact-pressure calculation,
to handle real velocities even when the sampling machinery is run
only at rational velocities.

Suppose a candidate lens is bracketed by established Views:
each candidate lattice contains the corresponding approximant;
and, up to arbitrarily small dilation (aperture down, depth up),
we have the reverse inclusion eventually. Then:

* the lens axioms pass to the limit in the rank metric;
* fencing uses only the first inclusion, since we already
  compare with unlimited depth at each fixed index;
* the lower bound uses the second inclusion on a positive aperture
  with just a little leeway. Take the approximant's achieved
  pressure difference quotient in that leeway. Thus the attainment
  check doesn't spend any absolute error that might swamp tiny masks.

In particular it suffices to approach from **one** side. This uses
dilation bracketing that works across all masks; it does not need
depth-continuity or differentiated data across apertures and velocities.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane.Thaw

set_option autoImplicit false

open Filter Topology

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
  {A : Type*} [GeneralizedBooleanAlgebra A]
  {M : Λ} {μ : A → ℝ} {J : ℝ}
  {L : A → ℝ → ℝ → Λ} {B : ℝ → ℝ}

structure Frame (M : Λ) (L : A → ℝ → ℝ → Λ) (μ : A → ℝ) (J : ℝ) (B : ℝ → ℝ) where
  pos : 0 < J
  cont : ContinuousOn B (Set.Icc 0 J)
  K : ℕ → A → ℝ → ℝ → Λ
  b : ℕ → Law
  ok : ∀ n, (b n).ok J
  view : ∀ n, View M (K n) μ (b n)
  limit : ∀ i ∈ Set.Icc 0 J, Tendsto (fun n => (b n).B i) atTop (𝓝 (B i))
  lower : ∀ n a i t, 0 ≤ i → 0 ≤ t → K n a i t ≤ L a i t
  upper : ∀ (f : ℝ), 1 < f → ∀ᶠ n in atTop, ∀ a i t, 0 ≤ i → 0 ≤ t →
    L a i t ≤ K n a (i/f) (f*t)

namespace Frame

variable (p : Frame M L μ J B) {i t : ℝ}

lemma fit (n) (hi : i ∈ Set.Icc 0 J) : (p.b n).ok i := ⟨hi.1,hi.2.trans (p.ok n).2⟩

def law : Law where
  J := J
  B := B
  pos := p.pos
  zero :=
    tendsto_nhds_unique (p.limit 0 ⟨le_rfl,p.pos.le⟩)
      (tendsto_const_nhds.congr fun n => (p.b n).zero.symm)
  mono _ hi _ hj ij := le_of_tendsto_of_tendsto' (p.limit _ hi) (p.limit _ hj)
    fun n => (p.b n).mono (p.fit n hi) (p.fit n hj) ij
  cont := p.cont

lemma squeezed [MetricSpace Λ] [RankMetric Λ] (a : A) (hi : 0 ≤ i) (ht : 0 ≤ t) :
    Tendsto (fun n => p.K n a i t) atTop (𝓝 (L a i t)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  -- Decide dilation from the error tolerance.
  let d (f : ℝ) := (i - i/f) * t
  have hc : ContinuousAt (fun f => BT.mass Λ * max (d f) 0) 1 := by
    unfold d; fun_prop (disch := norm_num)
  have : ∀ᶠ f in 𝓝[>] (1:ℝ), BT.mass Λ * max (d f) 0 < ε :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa [d]))
  obtain ⟨f, hfε, hf : 1 < f⟩ := (this.and self_mem_nhdsWithin).exists
  have hf0 := lt_trans zero_lt_one hf
  have hj := div_nonneg hi hf0.le
  have hj' := div_le_self hi hf.le
  filter_upwards [p.upper f hf] with n up
  have r := (p.view n).reach a
  have h : L a i t ≤ shift (p.K n a i t) (d f) :=
    (up a i t hi ht).trans <| (r.nest hj ht (le_mul_of_one_le_left ht hf.le)).trans <|
      (r.clip hj hj' ht).ge.trans inf_le_right
  rw [dist_eq_rdist, rdist, gap_eq_zero.mpr (p.lower n a i t hi ht), zero_add]
  exact (gap_mono_left h _).trans_lt (by rwa [gap_shift_self])

include p

lemma lens : Lens M L μ := by
  let := Ranked.metricSpace Λ
  have := RankMetric.topologicalLattice Λ
  have := RankMetric.orderClosedTopology Λ
  have isom (s) : Isometry (fun X : Λ => shift X s) :=
    Isometry.of_dist_eq fun X Y => by
      rw [dist_eq_rdist, dist_eq_rdist, rdist_shift_shift]
  refine ⟨(p.view 0).mass, (p.view 0).nonneg, fun a => ⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro t ht
    exact tendsto_nhds_unique (p.squeezed a le_rfl ht)
      (tendsto_const_nhds.congr fun n => ((p.view n).reach a |>.zero t ht).symm)
  · intro i j t hi hij ht
    exact tendsto_nhds_unique
      (tendsto_const_nhds.inf_nhds <|
        (isom _).continuous.continuousAt.tendsto.comp (p.squeezed a (hi.trans hij) ht))
      ((p.squeezed a hi ht).congr fun n => ((p.view n).reach a |>.clip hi hij ht).symm)
  · intro j s t hj hs hst
    exact le_of_tendsto_of_tendsto' (p.squeezed a hj (hs.trans hst)) (p.squeezed a hj hs)
      fun n => ((p.view n).reach a).nest hj hs hst
  · intro j t hj ht
    exact tendsto_nhds_unique (p.squeezed ⊥ hj ht)
      (tendsto_const_nhds.congr fun n => ((p.view n).bot hj ht).symm)
  · intro j t hj ht a c
    exact tendsto_nhds_unique (p.squeezed _ hj ht)
      (((p.squeezed a hj ht).inf_nhds (p.squeezed c hj ht)).congr
        fun n => ((p.view n).join hj ht a c).symm)

variable [RankCC Λ]

lemma fenced : Fenced M L μ p.law := by
  refine ⟨p.lens, fun a => ⟨p.lens.reach a, p.lens.nonneg a, ?_⟩⟩
  intro j hj
  apply ge_of_tendsto (tendsto_const_nhds.mul (p.limit j hj))
  filter_upwards with n
  refine le_trans ?_ (((p.view n).fence a).bound (p.fit n hj))
  exact gap_anti_right (Reach.le_slit.mpr fun t ht =>
    (Reach.slit_le M (p.K n a) j 1 ht).trans
      (sup_le_sup (p.lower n a j t hj.1 ht) le_rfl)) M

lemma thaw : View M L μ p.law := by
  apply p.fenced.of_short
  intro j hj hjp t ε ht he
  -- Work at two slightly reduced apertures, and arrange high rate
  -- already at the smaller one.
  let r := p.law.B j - ε
  obtain ⟨i,hi,hij,hr⟩ := p.law.approach hj hjp (show r < p.law.B j from sub_lt_self _ he)
  have hi' : i ∈ Set.Icc 0 J := ⟨hi.le,hij.le.trans hj.2⟩
  obtain ⟨f,hf1,hf⟩ := exists_between ((one_lt_div hi).mpr hij)
  have hf0 := lt_trans zero_lt_one hf1
  let k := j/f
  have hik : i < k := (lt_div_iff₀ hf0).mpr ((lt_div_iff₀' hi).mp hf)
  have hk : k ∈ Set.Icc 0 J :=
    ⟨(hi.trans hik).le,(div_le_self hj.1 hf1.le).trans hj.2⟩
  obtain ⟨n,up,hB⟩ :=
    ((p.upper f hf1).and ((p.limit i hi').eventually (lt_mem_nhds hr))).exists
  -- Increment from i to k reads as a clip of width x.
  have hd := mul_pos hf0 ht
  let x := (k-i) * (f*t)
  have hki := sub_pos.mpr hik
  have hx : x * r < (f*t) * ((p.b n).area k - (p.b n).area i) := calc
    _ = (f*t) * ((k-i) * r) := by unfold x; ring
    _ < (f*t) * ((p.b n).area k - (p.b n).area i) :=
      mul_lt_mul_of_pos_left
        ((mul_lt_mul_of_pos_left hB hki).trans_le
          ((p.b n).area_lower (p.fit n hi') (p.fit n hk) hik.le)) hd
  have hsec := (p.view n).sec (p.fit n hi') (p.fit n hk) hik.le hd.le
  filter_upwards [Mask.lit_pos, hsec.eventually (lt_mem_nhds hx)] with a ha h
  refine ⟨t, ⟨ht.le,le_rfl⟩, x, mul_pos hki hd, ?_⟩
  calc
    _ = x * r * μ a := by unfold r; ring
    _ ≤ clip M (p.K n a k (f*t)) x := ((lt_div_iff₀ ha).mp h).le
    _ ≤ _ := clip_anti_right (up a j t hj.1 ht.le) _ _

end Frame

end OAI.NumberTheory.Langlands.LatticeModifications.Pane.Thaw
