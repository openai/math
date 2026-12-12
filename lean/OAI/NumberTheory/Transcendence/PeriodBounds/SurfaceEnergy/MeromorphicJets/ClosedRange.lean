module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Dolbeault
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.LineNorms
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.CompactFibers
import OAI.NumberTheory.Transcendence.Geo.Analytic.Montel

/-!
# Compactness and closedness for ∂̄

Solutions bounded and RHS converging uniformly: compactness on each
small disk by subtracting the local ∂̄ solution and applying Montel.
Consequently finite-dimensional kernel, estimates, a dual criterion.

Key inputs `Geo.Analytic` Montel and ∂̄ primitive.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Line

variable [IsSurface S] [CompactSpace S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}
variable {a b : S → ℂ} {c : Tile S}

variable {ι : Type} {l : Filter ι}

/-- A local solution with a controlled limit. -/
private lemma Desk.converging (d : L.Desk c e) {a : ι → Pool S} {b : Pool S}
    (ha : ∀ i x, L.Clean (L.dye.read (a i)) x) (hb : ∀ x, L.Clean (L.dye.read b) x)
    (ht : Tendsto a l (𝓝 b)) :
    ∃ (u : ι → S → ℂ) (v : S → ℂ), ∀ z, ‖z‖ < 5 →
      (∀ i, L.Draw (u i) (L.dye.read (a i)) (c z)) ∧
      L.Draw v (L.dye.read b) (c z) ∧
      Tendsto (fun p : ι × ℂ => (u p.1 / e) (c p.2)) (l ×ˢ 𝓝 z)
        (𝓝 ((v / e) (c z))) := by
  obtain ⟨v,hv,-⟩ := d.solve hb
  choose t ht' htbound using (fun i => d.solve (fun x => (ha i x).sub (hb x)))
  refine ⟨fun i => t i + v,v, fun z hz =>
    ⟨fun i => by simpa using (ht' i z hz).add (hv z hz), hv z hz, ?_⟩⟩
  have h : ContinuousOn (fun w => (L.dye.size (dyed c e) (c w))⁻¹) (closedBall 0 6) := by
    intro w hw
    replace hw := mem_closedBall_zero_iff.mp hw
    have hx := c.map_source (d.mem hw)
    exact (((d.frame hw).dye_cont hx).comp (c.continuousAt (d.mem hw))).inv₀
      (L.dye.size_pos ((d.frame hw).dyed_ne hx)).ne' |>.continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall _ _).image_of_continuousOn h).bddAbove
  have hz' : ‖z‖ ≤ 6 := hz.le.trans (by norm_num)
  have hc := ((hv z hz).here.1.ratio (d.frame hz')).continuousAt.comp
    (c.continuousAt (d.mem hz'))
  have h0 : Tendsto (fun p : ι × ℂ => (t p.1 / e) (c p.2)) (l ×ˢ 𝓝 z) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun p => 24 * (‖a p.1 - b‖ * C)) ?_ ?_
    · filter_upwards [tendsto_snd.eventually
        ((isOpen_lt continuous_norm continuous_const).eventually_mem hz)] with p hp
      refine htbound _ _ (fun w hw => ?_) _ hp
      rw [← map_sub]
      exact L.dye.ratio_le ((d.frame hw).dyed_ne (c.map_source (d.mem hw)))
        (hC ⟨w,mem_closedBall_zero_iff.mpr hw,rfl⟩) (L.dye.le_norm ..)
    · simpa using (((ht.comp tendsto_fst).sub_const b).norm.mul_const C).const_mul 24
  simpa only [zero_add, Function.comp_def, Pi.div_apply, Pi.add_apply, add_div] using
    h0.add (hc.tendsto.comp tendsto_snd)

/-- Pass a bounded solution to a pointwise limit. -/
private lemma limit_draw {a : ι → Pool S} {b : Pool S} {s : ι → S → ℂ} {B : ℝ} [l.NeBot]
    (hs : ∀ i x, L.Draw (s i) (L.dye.read (a i)) x)
    (hn : ∀ᶠ i in l, ∀ x, L.ink.size (s i) x ≤ B)
    (ha : Tendsto a l (𝓝 b)) (hb : ∀ x, L.Clean (L.dye.read b) x)
    (ht : ∀ x, Tendsto (fun i => s i x) l (𝓝 (t x))) (x : S) :
    L.Draw t (L.dye.read b) x ∧
      Tendsto (fun p : ι × S => L.ink.size (s p.1 - t) p.2) (l ×ˢ 𝓝 x) (𝓝 0) := by
  obtain ⟨c,e,d,rfl⟩ := exists_desk L x
  -- Local solutions u → v, converging jointly in the frame.
  obtain ⟨u,v,h⟩ := d.converging (fun i x => (hs i x).clean) hb ha
  -- After their subtraction, holomorphic g pointwise converging to f.
  let g (i) := ((s i - u i) / e) ∘ c
  let f := ((t - v) / e) ∘ c
  have he := d.frame (z := 0) (by norm_num)
  obtain ⟨-,hv,hu⟩ := h 0 (by norm_num)
  have ev : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 5 :=
    (isOpen_lt continuous_norm continuous_const).eventually_mem (by norm_num)
  have ev' : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ ≤ 6 :=
    ev.mono fun _ hz => hz.le.trans (by norm_num)
  have gd {z : ℂ} (hz : ‖z‖ < 5) (i : ι) : DifferentiableAt ℂ (g i) z := by
    have hz' := hz.le.trans (by norm_num : (5:ℝ) ≤ 6)
    exact (((d.frame hz').read c (d.mem hz')).mp
      ((hs i _).diff ((h z hz).1 i))).differentiableAt
  -- Montel (bounds near z by hn + local control of frame/draw solution).
  have joint (z : ℂ) (hz : ‖z‖ < 5) :
      Tendsto (Function.uncurry g) (l ×ˢ 𝓝 z) (𝓝 (f z)) := by
    have hz' := hz.le.trans (by norm_num : (5:ℝ) ≤ 6)
    have de := d.frame hz'
    have cu := (h z hz).2.2
    obtain ⟨C,hC⟩ := (de.ink_cont.comp (c.continuousAt (d.mem hz'))).tendsto.inv₀
      (L.ink.size_pos de.2).ne' |>.isBoundedUnder_le
    obtain ⟨D,hD⟩ := cu.norm.isBoundedUnder_le
    rw [eventually_map] at hC hD
    refine Analytic.tendsto_joint_of_bdd (C := B * C + D) ?_ ?_
    · filter_upwards [tendsto_snd.eventually
        ((isOpen_lt continuous_norm continuous_const).eventually_mem hz),
        tendsto_snd.eventually hC, tendsto_fst.eventually hn, hD] with ⟨i,w⟩ hw hC' hi hu'
      refine ⟨gd hw i, ?_⟩
      unfold g
      rw [Function.comp_apply, Pi.div_apply, Pi.sub_apply, sub_div]
      exact (norm_sub_le ..).trans (add_le_add
        (L.ink.ratio_le (d.frame (hw.le.trans (by norm_num))).2 hC' (hi _)) hu')
    · simpa only [g,f,Function.comp_apply, Pi.div_apply, Pi.sub_apply, sub_div] using!
        ((ht (c z)).div_const (e (c z))).sub
          (cu.comp (tendsto_id.prodMk (tendsto_const_nhds (x := z))))
  have af : AnalyticAt ℂ f 0 :=
    Analytic.analyticAt_of_joint
      ((tendsto_snd.eventually ev).mono fun p hp => gd hp p.1) (ev.mono joint)
  have hd : L.Draw t (L.dye.read b) (c 0) := by
    simpa using ((he.read c d.zero).mpr af).draw.add hv
  refine ⟨hd, ?_⟩
  -- Also get convergence in fiber norm, joint so promotes to uniform on S.
  have hst : Tendsto (fun p : ι × ℂ => ((s p.1 - t) / e) (c p.2)) (l ×ˢ 𝓝 0) (𝓝 0) := by
    simpa only [Function.uncurry, g, f, Function.comp_apply, Pi.div_apply,
      Pi.sub_apply, sub_div, sub_add_cancel, sub_self] using!
      (((joint 0 (by norm_num)).add hu).sub
        (((hd.here.1.ratio he).continuousAt.comp (c.continuousAt d.zero)).tendsto.comp tendsto_snd))
  rw [← c.map_nhds_eq d.zero, ← map_id (f := l), prod_map_map_eq,
    tendsto_map'_iff]
  have hmul := hst.norm.mul ((he.ink_cont.comp (c.continuousAt d.zero)).tendsto.comp tendsto_snd)
  rw [norm_zero, zero_mul] at hmul
  exact hmul.congr' ((tendsto_snd.eventually ev').mono fun p hp =>
    (L.ink.ratio _ (d.frame hp).2).symm)

/-- Smooth ∂̄ graph as relation between sup norm spaces. -/
private def relation (L : Line S) : Submodule ℂ (Pool S × Pool S) where
  carrier := {p | ∀ x, L.Draw (L.ink.read p.1) (L.dye.read p.2) x}
  zero_mem' x := by rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]; exact draw_zero
  add_mem' hf hg x := by
    rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
    exact (hf x).add (hg x)
  smul_mem' c f hf x := by
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, map_smul]
    exact (hf x).smul _

private lemma pack (hs : ∀ x, L.Draw s a x) : ∃ v, L.ink.read v = s :=
  L.ink.mem_read_of_cont (continuous_iff_continuousAt.mpr fun x => (hs x).here.1.ink_cont)

private lemma dye_pack (ha : ∀ x, L.Clean a x) : ∃ v, L.dye.read v = a :=
  L.dye.mem_read_of_cont (continuous_iff_continuousAt.mpr fun x => (ha x).dye_cont)

private lemma squeeze {b : Pool S} (hb : ∀ x, L.Clean (L.dye.read b) x) :
    Squeeze (relation L) b := by
  intro ι l f a B hf hn ha
  have hn' : ∀ᶠ i in (l : Filter ι), ∀ x, L.ink.size (L.ink.read (f i)) x ≤ B :=
    hn.mono fun _ hi x => (L.ink.le_norm _ x).trans hi
  obtain ⟨s,hs⟩ : ∃ s : S → ℂ, ∀ x, Tendsto (fun i => L.ink.read (f i) x) l (𝓝 (s x)) :=
    ⟨_,fun x => Analytic.tendsto_limUnder_compact
      (isCompact_closedBall 0 (B / L.ink.wt x)) (hn'.mono fun _ hi =>
        mem_closedBall_zero_iff.mpr ((le_div_iff₀ (L.ink.pos x)).mpr (hi x)))⟩
  have h := limit_draw hf hn' ha hb hs
  obtain ⟨v,rfl⟩ := pack (fun x => (h x).1)
  exact ⟨v,fun x => (h x).1,L.ink.tendsto_of_joint (fun x => (h x).2)⟩

private lemma squeeze0 (L : Line S) : Squeeze (relation L) 0 :=
  squeeze (by rw [map_zero]; exact fun _ => draw_zero.clean)

/-! ## Consequences -/

lemma finite_globals (L : Line S) : FiniteDimensional ℂ L.globals := by
  have := Squeeze.finite (squeeze0 L)
  have hle : L.globals ≤ (Squeeze.fiber (relation L)).map L.ink.read := by
    intro s hs
    obtain ⟨v,rfl⟩ := pack (fun x => (hs x).draw)
    refine ⟨v, ?_, rfl⟩
    change ∀ x, L.Draw (L.ink.read v) (L.dye.read 0) x
    rw [map_zero]
    exact fun x => (hs x).draw
  exact FiniteDimensional.of_injective _ (Submodule.inclusion_injective hle)

/-- Sup norm bounded solve on image. -/
lemma bounded_solve (L : Line S) :
    ∃ C > (0:ℝ), ∀ a ∈ L.image, ∀ B, 0 ≤ B → (∀ x, L.dye.size a x ≤ B) →
      ∃ s, (∀ x, L.Draw s a x) ∧ (∀ x, L.ink.size s x ≤ C * B) := by
  obtain ⟨C,hC,h⟩ := Squeeze.bound (squeeze0 L)
  refine ⟨C,hC,fun a ha B hB hb => ?_⟩
  obtain ⟨v,rfl⟩ := L.dye.mem_read hb
  obtain ⟨t,ht⟩ := ha
  obtain ⟨u,rfl⟩ := pack ht
  obtain ⟨w,hw,hn⟩ := h v ⟨u,ht⟩
  exact ⟨L.ink.read w,hw,fun x => (L.ink.le_norm w x).trans
    (hn.trans (mul_le_mul_of_nonneg_left (L.dye.norm_le hB hb) hC.le))⟩

/-- An obstruction functional. Extended to all functions for convenience;
estimate on bounded forms. -/
structure Test (L : Line S) (p : (S → ℂ) →ₗ[ℂ] ℂ) : Prop where
  bound {a : S → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, L.dye.size a x ≤ B) : ‖p a‖ ≤ B
  kill {a : S → ℂ} (ha : a ∈ L.image) : p a = 0

lemma separate (ha : ∀ x, L.Clean a x) (hne : a ∉ L.image) :
    ∃ p, L.Test p ∧ p a ≠ 0 := by
  obtain ⟨b,rfl⟩ := dye_pack ha
  have hn : ¬ ∃ v, (v,b) ∈ relation L :=
    fun ⟨_,h⟩ => hne ⟨_,h⟩
  obtain ⟨q,hq,hb,hk⟩ := Squeeze.separate (squeeze ha) (squeeze0 L) hn
  obtain ⟨m,hm⟩ := L.dye.read.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr L.dye.read_injective)
  have eq (v : Pool S) : (q.comp m) (L.dye.read v) = q v :=
    congrArg q (LinearMap.congr_fun hm v)
  refine ⟨q.comp m, ⟨?_,?_⟩, by rwa [eq]⟩
  · intro a B hB h
    obtain ⟨v,rfl⟩ := L.dye.mem_read h
    rw [eq]
    exact (hb v).trans (L.dye.norm_le hB h)
  · rintro a ⟨t,ht⟩
    obtain ⟨v,rfl⟩ := dye_pack (fun x => (ht x).clean)
    obtain ⟨u,rfl⟩ := pack ht
    rw [eq]
    exact hk u v ht

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
