module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.LocalTiling
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.LevelCuts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.BoundaryRegularity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Prune local weak tilings to tile the whole surface

*Arithmetic estimates* §C7 (6518), smooth triangulation.
Compact induction: augmentation covering more of a countable dense set, by cutting at a
convenient level of a chart bump. See Recut. Credit PeriodBounds.SurfaceEnergy.MetricMesh.BoundaryRegularity (smooth extension).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

variable {S : Type} [TopologicalSpace S] {c : Coordinates S}
  {p : ℂ → S} {z : ℂ} {a b x : S} {s U : Set S}

lemma Signed.read {f : ℂ → ℂ} {r : ℝ} (h : Signed r f z) (hz : z ∈ patch)
    (ct : ContinuousOn p patch)
    (e : c.read a ∘ p =ᶠ[𝓝[patch] z] f)
    (ha : p z ∈ c.src a) (hb : p z ∈ c.src b) :
    ∃ g, Signed r g z ∧ c.read b ∘ p =ᶠ[𝓝[patch] z] g := by
  obtain ⟨k,ke,ks,dp⟩ := c.change ha hb
  have t : Signed 1 k (f z) := by
    rw [← e.eq_of_nhdsWithin hz]
    exact ⟨ks,by simpa only [one_mul]⟩
  exact ⟨_,by simpa only [mul_one] using t.comp h, (ke.comp_tendsto (ct z hz)).trans (e.fun_comp k)⟩

lemma Sound.bijective {f : ℂ → ℂ} (h : Sound f z) :
    Function.Bijective (fderiv ℝ f z) :=
  ((fderiv ℝ f z).toLinearMap.equivOfDetNeZero h.regular).bijective

lemma Brick.read (h : Brick c p) (ct : ContinuousOn p patch)
    (hz : z ∈ patch) (hb : p z ∈ c.src b) :
    ∃ g, Sound g z ∧ c.read b ∘ p =ᶠ[𝓝[patch] z] g := by
  obtain ⟨a,m,f,e,r⟩ := h
  obtain ⟨q,hq⟩ := r.sound hz
  obtain ⟨g,t,ge⟩ := hq.read hz ct e.eventuallyEq_nhdsWithin (m hz) hb
  exact ⟨g,⟨q,t⟩,ge⟩

open MeasureTheory Metric Recut

private def Knife (c : Coordinates S) (U : Set S) (F : S → ℝ) (L : Set ℝ) :=
  ∀ x ∈ closure U, ∃ a, x ∈ c.src a ∧
    ∃ g : ℂ → ℝ, F =ᶠ[𝓝 x] g ∘ c.read a ∧ ContDiffAt ℝ ∞ g (c.read a x) ∧
      (F x ∈ L → fderiv ℝ g (c.read a x) ≠ 0)

variable {F : S → ℝ} {L : Set ℝ}

private lemma Knife.continuousAt (h : Knife c U F L) (hx : x ∈ closure U) :
    ContinuousAt F x := by
  obtain ⟨a,m,g,e,s,_⟩ := h x hx
  exact (s.continuousAt.comp (c.continuousAt m)).congr e.symm

lemma patch_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ → E}
    (hz : z ∈ patch) (e : f =ᶠ[𝓝[patch] z] g) (s : ContDiffAt ℝ ∞ g z) :
    fderivWithin ℝ f patch z = fderiv ℝ g z := by
  rw [e.fderivWithin_eq_of_mem hz,
    fderivWithin_eq_fderiv (uniqueDiffOn_patch _ hz) (s.differentiableAt (by simp))]

private lemma Knife.pull (h : Knife c U F L) (r : Brick c p) (ct : ContinuousOn p patch)
    (m : MapsTo p patch (closure U)) (hz : z ∈ patch) :
    ContDiffWithinAt ℝ ∞ (F ∘ p) patch z ∧
      (F (p z) ∈ L → fderivWithin ℝ (F ∘ p) patch z ≠ 0) := by
  obtain ⟨a,u,g,e,sm,d⟩ := h _ (m hz)
  obtain ⟨f,n,ef⟩ := r.read ct hz u
  have eq : F ∘ p =ᶠ[𝓝[patch] z] g ∘ f :=
    (e.comp_tendsto (ct z hz)).trans (ef.fun_comp g)
  rw [show c.read a (p z) = f z from ef.eq_of_nhdsWithin hz] at sm d
  have s := sm.comp z n.smooth
  refine ⟨s.contDiffWithinAt.congr_of_eventuallyEq_of_mem eq hz, fun l => ?_⟩
  rw [patch_deriv hz eq s, fderiv_comp _ (sm.differentiableAt (by simp))
    (n.smooth.differentiableAt (by simp))]
  intro E
  apply d l
  ext v
  obtain ⟨w,rfl⟩ := n.bijective.2 v
  exact DFunLike.congr_fun E w

private lemma Knife.cut (h : Knife c U F L) (r : Brick c p) (ct : ContinuousOn p patch)
    (m : MapsTo p patch (closure U)) :
    ∀ᵐ k, k ∈ L → Halves (F ∘ p) k := by
  obtain ⟨g,s,e⟩ := MetricMesh.extend_patch (fun _ hz => (h.pull r ct m hz).1)
  filter_upwards [halves s] with k hk l V v
  have reg (z) (hz : z ∈ patch) (ek : g z = k) : fderiv ℝ g z ≠ 0 := by
    rw [← patch_deriv hz e.symm.eventuallyEq_nhdsWithin s.contDiffAt]
    apply (h.pull r ct m hz).2
    rwa [← ek,e hz] at l
  convert hk reg V v using 1
  exact (e.mono interior_subset).symm.inter_preimage_eq V

private lemma Knife.prune [T2Space S] (h : Knife c U F L) (su : s ⊆ U) (t : Tileable (Brick c) s) :
    ∀ᵐ k, k ∈ L → ∀ V, Half k V → Tileable (Brick c) (s ∩ F ⁻¹' V) := by
  obtain ⟨ι,fin,p,hp⟩ := t
  filter_upwards [ae_all_iff.mpr fun i => h.cut (hp.good i) (hp.continuous i)
    ((hp.closed_maps i).mono_right (closure_mono su))] with k hk l V v
  refine intersect hp (fun _ hx => mem_nhdsWithin_of_mem_nhds
    (h.continuousAt (subset_closure (su hx.1)) (v.op.mem_nhds hx.2)))
    (fun i => (hp.good i).inj) (fun i _ => (hp.good i).comp)
    (fun i => hk i l V v)

private lemma bump {W : Set ℂ} (hz : W ∈ 𝓝 z) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ Function.support g ⊆ W ∧ 0 < g z ∧
      ∀ w, g w ∈ Ioo 0 (g z) → fderiv ℝ g w ≠ 0 := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hz
  obtain ⟨d,hd,dh⟩ := exists_between hr
  let β : ContDiffBump z := ⟨d,r,hd,dh⟩
  let f (w : ℂ) := d^2 - ‖w-z‖^2
  refine ⟨fun w => f w * β w,
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).mul β.contDiff,
    ?_, ?_, fun w hw => ?_⟩
  · refine subset_trans (b := Function.support β) (fun _ hw => right_ne_zero_of_mul hw) ?_
    rwa [β.support_eq]
  · simpa [f,β.eventuallyEq_one.eq_of_nhds] using pow_pos hd 2
  · have b := sub_pos.mp (pos_of_mul_pos_left hw.1 β.nonneg)
    have e : (fun w => f w * β w) =ᶠ[𝓝 w] f := by
      filter_upwards [β.eventuallyEq_one_of_mem_ball (mem_ball_iff_norm.mpr
        ((sq_lt_sq₀ (norm_nonneg _) hd.le).mp b))] with v hv
      exact hv ▸ mul_one _
    have ne : w ≠ z := fun eq => hw.2.ne (congrArg (fun w => f w * β w) eq)
    have deriv := (((hasFDerivAt_id (𝕜 := ℝ) w).sub_const z).norm_sq.const_sub (d^2)).fderiv
    rw [e.fderiv_eq, show fderiv ℝ f w = _ from deriv]
    intro h
    have t := DFunLike.congr_fun h (w-z)
    change -(2 • inner ℝ (w-z) (w-z)) = 0 at t
    rw [neg_eq_zero, two_smul, ← two_mul] at t
    exact sub_ne_zero.mpr ne (by simpa using t)

lemma Coordinates.small {N : Set S} (hx : x ∈ c.src a) (hN : N ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 (c.read a x), c.src a ∩ c.read a ⁻¹' W ⊆ N := by
  have h := continuous_subtype_val.tendsto (⟨x,hx⟩ : c.src a) hN
  rw [(c.embedding a).toIsInducing.nhds_eq_comap,mem_map,mem_comap] at h
  obtain ⟨W,hW,sub⟩ := h
  exact ⟨W,hW,fun y hy => @sub ⟨y,hy.1⟩ hy.2⟩

private lemma knife [T2Space S] (h : Cutting c U) {N : Set S} (hN : N ∈ 𝓝 x) :
    ∃ F, Knife c U F (Ioo 0 (F x)) ∧ 0 < F x ∧ Function.support F ⊆ N := by
  obtain ⟨A,B,ha,hb,u,v,d⟩ :=
    (h.compact.inter_right (c.source x).isClosed_compl).separation_of_notMem
      (x := x) (fun e => e.2 (c.center x))
  obtain ⟨W,hW,sub⟩ := Coordinates.small (c.center x) (inter_mem hN (hb.mem_nhds v))
  obtain ⟨g,s,m,pos,reg⟩ := bump hW
  let F := (c.src x).indicator (g ∘ c.read x)
  have support : Function.support F ⊆ N ∩ B := by
    dsimp only [F]
    rw [support_indicator]
    exact fun _ hy => sub ⟨hy.1,m hy.2⟩
  have e {y} (m : y ∈ c.src x) : F y = g (c.read x y) := indicator_of_mem m _
  refine ⟨F, fun y hy => ?_, by rwa [e (c.center x)], support.trans inter_subset_left⟩
  by_cases ys : y ∈ c.src x
  · refine ⟨x,ys,g, ?_, s.contDiffAt, fun l => reg _ ?_⟩
    · filter_upwards [(c.source x).mem_nhds ys] with z hz using e hz
    · rwa [e ys,e (c.center x)] at l
  · have z : F =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [ha.mem_nhds (u ⟨hy,ys⟩)] with w hw
      by_contra ne
      exact disjoint_left.mp d hw (support ne).2
    exact ⟨y,c.center y,fun _ => 0,z,contDiffAt_const,
      fun l => (l.1.ne' z.eq_of_nhds).elim⟩

open TopologicalSpace

lemma Coordinates.isSeparable (c : Coordinates S) {K : Set S} (k : IsCompact K) :
    IsSeparable K := by
  refine k.induction_on ?_ ?_ ?_ ?_
  · exact countable_empty.isSeparable
  · exact fun _ _ sub h => h.mono sub
  · exact fun _ _ => IsSeparable.union
  · intro x _
    have := (c.embedding x).toIsInducing.secondCountableTopology
    exact ⟨_,mem_nhdsWithin_of_mem_nhds ((c.source x).mem_nhds (c.center x)),.of_subtype _⟩

/-- Augmentation covering `D ∩ K` more of the dense set `D`. -/
private def Augment (c : Coordinates S) (U D K : Set S) :=
  ∀ s ⊆ U, Tileable (Brick c) s →
    ∃ t ⊆ U, Tileable (Brick c) t ∧ D ∩ s ⊆ t ∧ D ∩ K ⊆ t

variable [T2Space S]

private lemma Cutting.augment (h : Cutting c U) {D : Set S} (cnt : D.Countable)
    (du : D ⊆ U) : Augment c U D (closure U) := by
  refine h.compact.induction_on ?_ ?_ ?_ ?_
  · exact fun s su t => ⟨s,su,t,inter_subset_right,by simp⟩
  · intro A B sub hb s su t
    obtain ⟨r,ru,tr,sr,br⟩ := hb s su t
    exact ⟨r,ru,tr,sr,fun _ m => br ⟨m.1,sub m.2⟩⟩
  · intro A B ha hb s su t
    obtain ⟨r,ru,tr,sr,ar⟩ := ha s su t
    obtain ⟨q,qu,tq,rq,bq⟩ := hb r ru tr
    exact ⟨q,qu,tq, fun _ m => rq ⟨m.1,sr m⟩,by
      rw [inter_union_distrib_left]; exact union_subset (fun _ m => rq ⟨m.1,ar m⟩) bq⟩
  · intro x hx
    obtain ⟨r,ru,tr,rn⟩ := h.tile_near hx
    obtain ⟨N,hN,nr⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp rn
    obtain ⟨F,knife,pos,supp⟩ := knife h hN
    obtain ⟨d,hd,dx⟩ := exists_between pos
    refine ⟨_,mem_nhdsWithin_of_mem_nhds (show F ⁻¹' Ioi d ∈ 𝓝 x from
      knife.continuousAt hx (lt_mem_nhds dx)), fun s su ts => ?_⟩
    have fr : ∃ᶠ k in ae volume, k ∈ Ioo 0 d :=
      fun e => (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hd)).ne'
        (compl_mem_ae_iff.mp e)
    have miss : ∀ᵐ k, k ∉ F '' D :=
      compl_mem_ae_iff.mpr ((cnt.image F).measure_zero volume)
    obtain ⟨k,⟨hk,kd⟩,mk,sk,rk⟩ := (fr.and_eventually (miss.and
      ((knife.prune su ts).and (knife.prune ru tr)))).exists
    have l : k ∈ Ioo 0 (F x) := ⟨hk,kd.trans dx⟩
    have big {y} (hy : y ∈ D) (lt : k < F y) : y ∈ r ∩ F ⁻¹' Ioi k :=
      ⟨nr ⟨supp (hk.trans lt).ne',du hy⟩,lt⟩
    refine ⟨_,union_subset (inter_subset_left.trans su) (inter_subset_left.trans ru),
      (sk l _ (.inl rfl)).union (rk l _ (.inr rfl)) (disjoint_left.mpr fun {y} a b =>
        (show F y < k from a.2).not_gt b.2), ?_, fun _ m => .inr (big m.1 (kd.trans m.2))⟩
    intro y m
    have ne : F y ≠ k := fun e => mk ⟨_,m.1,e⟩
    exact ne.lt_or_gt.imp (fun lt => ⟨m.2,lt⟩) (big m.1)

/-- A finite tiling by regular triangles; no compatibility requested yet. -/
lemma Cutting.tileable (h : Cutting c U) : Tileable (Brick c) U := by
  obtain ⟨D,cnt,dense⟩ := c.isSeparable h.compact
  obtain ⟨t,tu,tt,_,sub⟩ := h.augment (cnt.mono (inter_subset_right (s := U)))
    inter_subset_left ∅ (empty_subset _) Tileable.empty
  have dt : U ∩ D ⊆ t := fun _ m => sub ⟨m,subset_closure m.1⟩
  exact tt.dense tu (fun _ m => closure_mono dt (h.open_U.inter_closure
    ⟨m,dense (subset_closure m)⟩))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
