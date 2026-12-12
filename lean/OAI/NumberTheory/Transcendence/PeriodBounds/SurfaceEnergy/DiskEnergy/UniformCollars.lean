module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.TranslatedPoints

/-!
# Uniform collar estimates

Combine translation estimates with linear-in-depth angular control
to obtain *Arithmetic estimates* C.8 (in testing generality).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

variable {ι : Type} {P : ι → Port S} {h C : ℝ}
universe u

/-- The collar estimates with constants h (log width) and C, including
positivity and extension geometry. -/
structure Harbor (P : ι → Port S) (h C : ℝ) : Prop where
  wide : 0 < h
  pos : 0 < C
  outer : Legal (puff P h)
  calm : Calm.{u} P h C

theorem Harbor.legal (H : Harbor P h C) : Legal P :=
  H.outer.puff_base H.wide.le

theorem Harbor.width (H : Harbor P h C) (i : ι) : Width P i h :=
  H.outer.width H.wide i

theorem Port.dist_offset (p : Port S) (t : ℝ) (z y : Circle) :
    dist (p.offset t z) (p.offset t y) = (p.add t).radius * dist z y := by
  change _ = _ * dist (z : ℂ) (y : ℂ)
  simp [offset, dist_eq_norm, ← mul_sub, abs_of_pos (p.add t).radius_pos]

variable [IsSurface S] [CompactSpace S] [Finite ι]

private theorem wrap (hh : 0 < h) (hp : Legal (puff P h))
    (hc : 1 ≤ C * h)
    (outer :
      ∀ {X : Type u} [MetricSpace X] [WSpace X] [DiskSpace X]
        {c : X → X → ℝ → ℝ}, Tester c →
        ∀ {a : ι → X} {f : S → X}, Filled P a f →
          ∀ {D : ℝ}, 0 ≤ D → (∀ i j, c (a i) (a j) D ≤ 0) →
            ∀ i z w, c (f ((P i).read h z)) (f ((P i).read h w))
              (C * D * h * dist z w) ≤ 0) :
    Harbor.{u} P h C := by
  have cp : 0 < C := pos_of_mul_pos_left (one_pos.trans_le hc) hh.le
  have tested {X : Type u} [MetricSpace X] [WSpace X] [DiskSpace X]
      {c : X → X → ℝ → ℝ} (ht : Tester c)
      {a : ι → X} {f : S → X} (hf : Filled P a f)
      {D : ℝ} (hd : 0 ≤ D) (ha : ∀ i j, c (a i) (a j) D ≤ 0)
      (i : ι) {s : ℝ} (hs : s ∈ Icc 0 h) (z : Circle) :
      c (a i) (f ((P i).read s z)) (C * D * s) ≤ 0 ∧
      c (f ((P i).read s z)) (a i) (C * D * s) ≤ 0 ∧
      ∀ w, c (f ((P i).read s z)) (f ((P i).read s w)) (C * D * s * dist z w) ≤ 0 := by
    have hw := hp.width hh i
    have H := hp.puff_base hh.le
    have scale : D * (s/h) ≤ C * D * s := by
      rw [← mul_div_assoc, div_le_iff₀ hh]
      have hs' := hs.1
      linear_combination D * s * hc
    refine ⟨ht.relax (ht.begins H hf ha hw hs z) scale, ht.swap.relax
      (ht.swap.begins H hf (fun i j => ha j i) hw hs z) scale, fun w => ?_⟩
    have hg := hf.lining hw
    convert ht.trim hh hg hg z w (L := 0) (R := C*D*h*dist z w) ?_ ?_ hs using 2
    · field_simp; ring
    · intro j
      rw [hf.eq i ((P i).read_zero_mem _), hf.eq i ((P i).read_zero_mem _)]
      exact ht.self _
    · intro j
      simpa only [spin_isometry] using outer ht hf hd ha i (z*j) (w*j)
  refine ⟨hh, cp, hp, ⟨?_, ?_⟩⟩
  · intro X _ _ _ _ _ c ht
    exact tested ht
  · intro X _ _ _ _ _ a f hf D ha i s hs z
    have hd := dist_nonneg.trans (ha i i)
    have check {x : ℝ} (hx : x ∈ Icc 0 h) := tested Tester.distance hf hd (fun i j => sub_nonpos.mpr (ha i j)) i hx
    refine ⟨sub_nonpos.mp (check hs z).2.1, fun _ => sub_nonpos.mp ((check hs z).2.2 _), fun t ht => ?_⟩
    have ht' := hs.1.trans_lt ht.1
    rw [mul_right_comm _ s]
    exact (hf.lining ((hp.width hh i).mono ht' ht.2)).tracks ht'
      (fun _ => hf.eq i ((P i).read_zero_mem _)) (by positivity)
      (fun y z => sub_nonpos.mp ((check ⟨ht'.le, ht.2⟩ y).2.2 z))
      ⟨hs.1,ht.1.le⟩ z

open TranslatedPoints

variable [MeromorphicJets.ImmersionExistence]

private theorem reservoirs (H : Rig P h) :
    ∃ C, 0 < C ∧ ∀ r : ι → ℝ, (∀ i, r i ∈ Icc h (3*h)) →
      Harbor.{u} (widen P r) h C := by
  choose B bpos b using H.ports.{u}
  let R := fun i => (puff P (4*h) i).radius
  obtain ⟨M, hm⟩ := (finite_range fun i => B i * R i).bddAbove
  let C := max M 1 / h
  have ce : max M 1 = C * h := (div_mul_cancel₀ _ H.pos.ne').symm
  refine ⟨C, div_pos (one_pos.trans_le (le_max_right ..)) H.pos, fun r hr => ?_⟩
  have hr' (i) : r i + h ≤ 4*h := by linarith [(hr i).2]
  refine wrap H.pos ?_ ((le_max_right ..).trans_eq ce) ?_
  · change Legal (widen (widen P r) fun _ => h)
    rw [widen_widen]
    exact H.legal.puff_widen hr'
  intro X _ _ _ c ht a f hf D hd ha i z w
  let e : Experiment P h := ⟨r, hr, X, c, ht, a, f, hf, D, hd, ha⟩
  rw [widen_apply, Port.read_add, Port.read_add]
  have rad : ((P i).add (r i + h)).radius ≤ R i := (P i).radius_mono (hr' i)
  have off (z : Circle) : (P i).offset (r i + h) z ∈ closedBall 0 (R i) := by
    simpa [mem_closedBall]
  refine ht.relax (b i _ (off z) _ (off w) e) ?_
  change D * _ ≤ _
  rw [Port.dist_offset]
  have m := (mul_le_mul_of_nonneg_left rad (bpos i).le).trans
    ((hm (mem_range_self i)).trans ((le_max_left ..).trans_eq ce))
  linear_combination D * dist z w * m

omit [CompactSpace S] [MeromorphicJets.ImmersionExistence] in
private theorem prepare (hp : Legal P) :
    ∃ Q h, Rig Q h ∧ ∀ r : ι → ℝ, (∀ i, |r i| ≤ h) →
      ∃ s : ι → ℝ, (∀ i, s i ∈ Icc h (3*h)) ∧ widen Q s = widen P r := by
  obtain ⟨w, hw, hl⟩ := hp.buffer
  let h := w/2
  refine ⟨puff P (-w), h, ⟨half_pos hw, ?_⟩, fun r hr => ?_⟩
  · rwa [puff_puff, show -w + 4*h = w by unfold h; ring]
  · refine ⟨fun i => w + r i, fun i => ?_, ?_⟩
    · unfold h at *
      constructor <;> linarith [(abs_le.mp (hr i)).1, (abs_le.mp (hr i)).2]
    · funext i; simp [puff, widen, Port.add_add]

/-- Uniform in radii near a given configuration. -/
theorem Legal.harbors (hp : Legal P) :
    ∃ h C, 0 < h ∧ 0 < C ∧
      ∀ r : ι → ℝ, (∀ i, |r i| ≤ h) → Harbor.{u} (widen P r) h C := by
  obtain ⟨Q,h,H,e⟩ := prepare hp
  obtain ⟨C,hc,b⟩ := reservoirs.{u} H
  refine ⟨h,C,H.pos,hc,fun r hr => ?_⟩
  obtain ⟨_, hs, he⟩ := e r hr
  exact he ▸ b _ hs

theorem Legal.harbor (hp : Legal P) :
    ∃ h C, Harbor.{u} P h C := by
  obtain ⟨h,C,hh,_,b⟩ := hp.harbors.{u}
  exact ⟨h,C, by simpa using b 0 (fun i => by simpa using hh.le)⟩

theorem Legal.equi (hp : Legal P) (t : Tile S) {z : ℂ} (hz : z ∈ t.source) :
    ∃ C : ℝ, 0 < C ∧ ∃ k ∈ 𝓝 z,
      ∀ {X : Type u} [MetricSpace X] [WSpace X] [DiskSpace X]
        {c : X → X → ℝ → ℝ}, Tester c →
        ∀ {a : ι → X} {f : S → X}, Filled P a f →
        ∀ D : ℝ, 0 ≤ D → (∀ i j, c (a i) (a j) D ≤ 0) →
          ∀ x ∈ k, ∀ y ∈ k, c (f (t x)) (f (t y)) (C * D * dist x y) ≤ 0 := by
  obtain ⟨Q,h,H,e⟩ := prepare hp
  obtain ⟨s,hs,he⟩ := e 0 (fun i => by simpa using H.pos.le)
  rw [widen_zero] at he
  obtain ⟨C,k,hk,b⟩ := H.tile.{u} t hz
  refine ⟨max C 1, one_pos.trans_le (le_max_right ..), k, hk, ?_⟩
  intro X _ _ _ c ht a f hf D hd ha x hx y hy
  rw [mul_comm _ D, mul_assoc]
  exact (b x hx y hy).mono (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
    ⟨s,hs,X,c,ht,a,f,he.symm ▸ hf,D,hd,ha⟩

section

variable {X : Type u} [MetricSpace X]

omit [IsSurface S] [CompactSpace S] [MeromorphicJets.ImmersionExistence] in
theorem diameter_bound (a : ι → X) : ∃ D, 0 ≤ D ∧ ∀ i j, dist (a i) (a j) ≤ D :=
  ⟨_, Metric.diam_nonneg, fun i j => Metric.dist_le_diam_of_mem (finite_range a).isBounded
    (mem_range_self i) (mem_range_self j)⟩

variable [WSpace X] [DiskSpace X]

theorem Filled.lip {a : ι → X} {f : S → X} (hf : Filled P a f) (hp : Legal P) : Lip f := by
  intro t z hz
  obtain ⟨D,hd,ha⟩ := diameter_bound a
  obtain ⟨C,hc,k,hk,b⟩ := hp.equi.{u} t hz
  exact ⟨⟨C*D, mul_nonneg hc.le hd⟩, k, mem_nhdsWithin_of_mem_nhds hk,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => sub_nonpos.mp
      (b Tester.distance hf D hd (fun i j => sub_nonpos.mpr (ha i j)) _ hx _ hy)⟩

end
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
