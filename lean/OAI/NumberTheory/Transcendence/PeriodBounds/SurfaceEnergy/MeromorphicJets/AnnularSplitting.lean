module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GluingPerturbation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.JetPrescription


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

def inside (c : Tile S) (R : ℝ) := c '' ball 0 R
def outside (c : Tile S) (r : ℝ) := (c '' closedBall 0 r)ᶜ

section
variable {c : Tile S} {r R : ℝ} {z : ℂ}

/-- Chart includes disk. -/
def Basin (c : Tile S) (R : ℝ) := closedBall 0 R ⊆ c.source

lemma Basin.mono (hc : Basin c R) (h : r ≤ R) : Basin c r :=
  (closedBall_subset_closedBall h).trans hc

lemma Basin.on_ball (hc : Basin c R) : ball 0 R ⊆ c.source :=
  ball_subset_closedBall.trans hc

lemma Basin.op (hc : Basin c R) : IsOpen (inside c R) :=
  c.isOpen_image_of_subset_source isOpen_ball hc.on_ball

lemma Basin.out [T2Space S] (hc : Basin c R) : IsOpen (outside c R) :=
  ((isCompact_closedBall ..).image_of_continuousOn
    (c.continuousOn.mono hc)).isClosed.isOpen_compl

lemma Basin.out_iff (hc : Basin c r) (hz : z ∈ c.source) :
    c z ∈ outside c r ↔ r < ‖z‖ := by
  rw [outside, mem_compl_iff,
    c.injOn.mem_image_iff hc hz,mem_closedBall_zero_iff,not_le]

lemma out_in (h : r < R) : (inside c R)ᶜ ⊆ outside c r :=
  compl_subset_compl.mpr (image_mono (closedBall_subset_ball h))

lemma out_mono (h : r ≤ R) : outside c R ⊆ outside c r :=
  compl_subset_compl.mpr (image_mono (closedBall_subset_closedBall h))

lemma hoop_ball : hoop r R ⊆ ball 0 R := fun _ hz => mem_ball_zero_iff.mpr hz.2

lemma Basin.comp (hc : Basin c R) (h : 0 < R) : inside c R ⊆ connectedComponent (c 0) :=
  ((convex_ball _ _).isPreconnected.image c (c.continuousOn.mono hc.on_ball)).subset_connectedComponent
    (mem_image_of_mem c (mem_ball_self h))

lemma Basin.overlap (hc : Basin c R) (h : r < R) {x : S}
    (hx : x ∈ inside c R) (hy : x ∈ outside c r) :
    x ∈ c.target ∧ c.symm x ∈ hoop r R := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [c.left_inv (hc.on_ball hz)]
  exact ⟨c.map_source (hc.on_ball hz), ((hc.mono h.le).out_iff (hc.on_ball hz)).mp hy, mem_ball_zero_iff.mp hz⟩

lemma Basin.region (hc : Basin c R) {z : ℂ} (hz : z ∈ hoop r R) :
    c z ∈ outside c r :=
  ((hc.mono (hz.1.trans hz.2).le).out_iff (hc.on_ball (hoop_ball hz))).mpr hz.1

end

open Line BoundedFunctions
variable [IsSurface S] [CompactSpace S] {c : Tile S} {x : S} {z : ℂ} {r R s : ℝ}

lemma Line.Clear.split₂ {L : Line S} (hc : L.Clear)
    {U V : Set S} (hu : IsOpen U) (hv : IsOpen V) (cov : Uᶜ ⊆ V)
    {f : S → ℂ} (hf : ∀ x ∈ U ∩ V, L.Regular f x) :
    ∃ g h, (∀ x ∈ U, L.Regular g x) ∧ (∀ x ∈ V, L.Regular h x) ∧
      EqOn f (h - g) (U ∩ V) := by
  let w (i : Bool) := bif i then V else U
  let s (i : Bool) := bif i then f else 0
  have ho : ∀ i, IsOpen (w i) := Bool.forall_bool.mpr ⟨hu,hv⟩
  have hw x : ∃ i, x ∈ w i := by
    by_cases hx : x ∈ U
    · exact ⟨false,hx⟩
    · exact ⟨true,cov hx⟩
  have e : ∀ i j, ∀ x ∈ w i ∩ w j, L.Regular (s j - s i) x := by
    rintro (_|_) (_|_) x hx <;> simp [s]
    · exact regular_zero
    · exact hf x hx
    · exact (hf x ⟨hx.2,hx.1⟩).neg
    · exact regular_zero
  obtain ⟨t,ht,h⟩ := hc.split ho hw _ e (by intros; simp only [Pi.sub_apply]; ring)
  exact ⟨_,_, ht false, ht true, by simpa [s,w] using h false true⟩

lemma poles_at (x : S) : ∃ (D : Divs S) (n : ℕ),
    ((bare S).twist D).Clear ∧ D x = n ∧ ∀ y ∈ connectedComponent x, y ≠ x → D y = 0 := by
  classical
  have h : Hits (insert x (connectedComponent x)ᶜ) := by
    intro y
    by_cases hy : y ∈ connectedComponent x
    · exact ⟨x,(connectedComponent_eq hy) ▸ mem_connectedComponent, mem_insert ..⟩
    · exact ⟨y,mem_connectedComponent,Or.inr hy⟩
  obtain ⟨P,hp,hs⟩ := h.small
  obtain ⟨y,hy,hyp⟩ := hp x
  obtain rfl := (hs hyp).resolve_right (not_not_intro hy)
  obtain ⟨n,hn⟩ := (bare S).high hp
  exact ⟨_,_,hn,stake_in hyp, fun z hz hne => stake_out (fun h => ((hs h).resolve_left hne) hz)⟩

/-- Split an analytic function on the overlap. The inside part
may have a pole bounded independently of the data. -/
lemma Basin.split (hc : Basin c R) (hr : 0 ≤ r) (hR : r < R) :
    ∃ n : ℕ, ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (hoop r R) →
      ∃ (h : S → ℂ) (g : ℂ → ℂ),
        (∀ x ∈ outside c r, HolAt h x) ∧ AnalyticOnNhd ℂ g (ball 0 R) ∧
        ∀ z ∈ hoop r R, f z = h (c z) - g z / z^n := by
  obtain ⟨D,n,hd,hn,hv⟩ := poles_at (c 0)
  refine ⟨n, fun f hf => ?_⟩
  let C := connectedComponent (c 0)
  have hC : IsClopen C :=
    letI := ChartedSpace.locallyConnectedSpace ℂ S
    isClopen_connectedComponent
  have sub : inside c R ⊆ C := hc.comp (hr.trans_lt hR)
  have out (x) (hx : x ∈ outside c r) (hm : x ∈ C) : D x = 0 :=
    hv x hm (fun e => hx ⟨0,mem_closedBall_self hr,e.symm⟩)
  obtain ⟨a,h,ha,hh,eq⟩ := hd.split₂ hc.op (hc.mono hR.le).out (out_in hR)
    (f := f ∘ c.symm) (fun x hx => by
      obtain ⟨h1,h2⟩ := hc.overlap hR hx.1 hx.2
      exact (twist_reg (out x hx.2 (sub hx.1))).mpr (bare_reg.mpr
        ((holAt_iff_analyticAt.mpr (hf _ h2)).comp _ (c.hol_symm h1))))
  have hrh x (hx : x ∈ outside c r) : HolAt (C.indicator h) x := by
    by_cases hm : x ∈ C
    · exact hol_congr (bare_reg.mp ((twist_reg (out x hx hm)).mp (hh x hx)))
        ((hC.isOpen.eventually_mem hm).mono fun _ hy => (indicator_of_mem hy _).symm)
    · exact hol_congr hol_const
        ((hC.compl.isOpen.eventually_mem hm).mono fun _ hy => (indicator_of_notMem hy _).symm)
  let t := (⇑c.symm)^n * a
  have ht z (hz : z ∈ ball 0 R) (hd : D (c z) = 0) : (bare S).Regular t (c z) := by
    refine bare_reg.mpr (((c.hol_symm (c.map_source (hc.on_ball hz))).pow _).mul ?_)
    exact bare_reg.mp ((twist_reg hd).mp (ha _ ⟨z,hz,rfl⟩))
  have h0 : (bare S).Safe t (c 0) := by
    have hz := mem_ball_self (x := (0:ℂ)) (hr.trans_lt hR)
    have hl := delta_zpow (coords c (c.map_source (hc.on_ball hz))) n
    rw [show delta c.symm (c 0) = c.symm by ext; simp [delta,c.left_inv (hc.on_ball hz)]] at hl
    simpa [hn] using hl.low.mul (twist_safe.mp (ha _ ⟨_,hz,rfl⟩).safe)
  refine ⟨_,(bare S).mend t ∘ c,hrh, fun z hz => ?_,fun z hz => ?_⟩
  · apply (read_hol c (hc.on_ball hz)).mp
    apply bare_reg.mp
    apply Low.mend
    by_cases e : c z = c 0
    · rwa [e]
    · exact (ht z hz (hv _ (sub ⟨_,hz,rfl⟩) e)).safe
  · have hx : c z ∈ inside c R := ⟨z,hoop_ball hz,rfl⟩
    have hy := hc.region hz
    rw [Function.comp_apply,(ht _ (hoop_ball hz) (out _ hy (sub hx))).mend_eq,
      indicator_of_mem (sub hx)]
    simpa [t,c.left_inv (hc.on_ball (hoop_ball hz)), hoop_ne hr hz] using eq ⟨hx,hy⟩

omit [IsSurface S] [CompactSpace S] in
lemma Basin.outer (hc : Basin c R) {h : S → ℂ}
    (hh : ∀ x ∈ outside c r, HolAt h x) (hz : z ∈ hoop r R) :
    AnalyticAt ℂ (h ∘ c) z :=
  (read_hol c (hc.on_ball (hoop_ball hz))).mp (hh _ (hc.region hz))

lemma Basin.diff_split (hc : Basin c R) (hr : 0 ≤ r) (hR : r < R) :
    ∃ n : ℕ, ∀ y : ℂ → ℂ, AnalyticOnNhd ℂ y (hoop r R) →
      ∃ (h : S → ℂ) (q : ℂ → ℂ),
        (∀ x ∈ outside c r, HolAt h x) ∧ AnalyticOnNhd ℂ q (ball 0 R) ∧
        Stitch c (hoop r R) (fun z => (z^n)⁻¹) y h q := by
  obtain ⟨n,hs⟩ := hc.split hr hR
  refine ⟨n+1, fun y hy => ?_⟩
  obtain ⟨a,f,hf⟩ := prim hr hR hy
  obtain ⟨h,g,hh,hg,eq⟩ := hs f (DifferentiableOn.analyticOnNhd
    (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt) open_hoop)
  refine ⟨_,fun z => z * deriv g z - (n:ℂ) * g z - a * z^n,hh, fun z hz => ?_,fun z hz => ?_⟩
  · have := hg z hz
    exact ((analyticAt_id.mul this.deriv).sub (analyticAt_const.mul this)).sub
      (analyticAt_const.mul (analyticAt_id.pow _))
  · have hn := hoop_ne hr hz
    have e := (hf z hz).unique (((hc.outer hh hz).differentiableAt.hasDerivAt.sub
      ((hg z (hoop_ball hz)).differentiableAt.hasDerivAt.div (hasDerivAt_pow n z)
        (pow_ne_zero _ hn))).congr_of_eventuallyEq ((open_hoop.eventually_mem hz).mono eq))
    rw [sub_eq_iff_eq_add.mp e]
    cases n with
    | zero => simp; field_simp; ring
    | succ n =>
      simp only [pow_succ,Nat.add_sub_cancel]
      field_simp
      ring

omit [IsSurface S] [CompactSpace S] in
lemma BoundedFunctions.seal {u : Set S} {g : S → ℂ} (h : ∀ x ∈ u, HolAt g x)
    (hb : ∃ C, ∀ x ∈ u, ‖g x‖ ≤ C) :
    ∃ f : BoundedFunctions u, EqOn (tap f) g u :=
  have ⟨C,hC⟩ := hb
  have ⟨f,hf,_⟩ := BoundedFunctions.extend (le_max_left 0 C) h (fun _ hx => le_max_of_le_right (hC _ hx))
  ⟨f,hf⟩

lemma Basin.spill (hc : Basin c R) (hr : 0 ≤ r) (hs : r < s) (hR : s < R) :
    ∃ n : ℕ, CarryBound c (outside c s) (ball 0 R) (hoop r R) (hoop s R)
      (fun z => (z^n)⁻¹) := by
  have h0R := hs.trans hR
  have hc₁ := hc.mono h0R.le
  have hc₂ := hc.mono hR.le
  obtain ⟨n,sol⟩ := hc.diff_split hr h0R
  refine ⟨n,fun y => ?_⟩
  obtain ⟨h,q,hh,hq,eq⟩ := sol (tap y) (fun _ hz => holAt_iff_analyticAt.mp (y.hol open_hoop hz))
  have hb : ∃ C, ∀ x ∈ outside c s, ‖h x‖ ≤ C := by
    obtain ⟨C,hC⟩ := hc₂.op.isClosed_compl.isCompact.exists_bound_of_continuousOn
      (fun _ hx => (hh _ (out_in hs hx)).continuousAt.continuousWithinAt)
    exact ⟨C, fun _ hx => hC _ (fun hh => hx (image_mono ball_subset_closedBall hh))⟩
  have hqb : ∃ C, ∀ z ∈ ball 0 R, ‖q z‖ ≤ C := by
    obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (hq.continuousOn.mono (closedBall_subset_ball hR))
    have ct : ContinuousOn (deriv (h ∘ c)) (bezel s R) := by
      intro z hz
      have hz' := hc (mem_closedBall_zero_iff.mpr hz.2)
      exact ((read_hol c hz').mp
        (hh _ ((hc₁.out_iff hz').mpr (hs.trans_le hz.1)))).deriv.continuousAt.continuousWithinAt
    obtain ⟨C,hC⟩ := compact_bezel.exists_bound_of_continuousOn ct
    refine ⟨max B (R^n * (C + ‖y‖)),fun z hz => ?_⟩
    rcases le_or_gt ‖z‖ s with hzs | hzs
    · exact le_max_of_le_left (hB _ (mem_closedBall_zero_iff.mpr hzs))
    apply le_max_of_le_right
    have hzr := mem_ball_zero_iff.mp hz
    have hn := norm_pos_iff.mp (hr.trans_lt (hs.trans hzs))
    have e : (z^n)⁻¹ * q z = deriv (h ∘ c) z - tap y z := by
      rw [eq z ⟨hs.trans hzs,hzr⟩,sub_sub_cancel]
    rw [(inv_mul_eq_iff_eq_mul₀ (pow_ne_zero n hn)).mp e, norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzr.le _)
      ((norm_sub_le ..).trans (add_le_add (hC _ ⟨hzs.le,hzr.le⟩) (y.bound _)))
      (norm_nonneg _) (pow_nonneg (hr.trans h0R.le) _)
  obtain ⟨a,ha⟩ := BoundedFunctions.seal (fun _ hx => hh _ (out_mono hs.le hx)) hb
  obtain ⟨b,hb⟩ := BoundedFunctions.seal (fun _ hz => holAt_iff_analyticAt.mpr (hq _ hz)) hqb
  refine ⟨a,b,fun z hz => ?_⟩
  have he : tap a ∘ c =ᶠ[𝓝 z] h ∘ c :=
    (open_hoop.eventually_mem hz).mono fun _ hx => ha (hc.region hx)
  rw [he.deriv_eq,hb (hoop_ball hz)]
  exact eq z (hoop_mono hs.le le_rfl hz)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
