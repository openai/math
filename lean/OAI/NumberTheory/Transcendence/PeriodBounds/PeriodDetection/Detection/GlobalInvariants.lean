module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import all OAI.NumberTheory.Transcendence.MumfordTate.H.VHSFibers
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.SolEquiv
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Shared.TensorPoly
import OAI.Analysis.Harmonic.Subharmonic

-- BoundaryCharts, charts

/-!
# A trap for a global invariant

Subharmonic Liouville on the smooth algebraic base (via good compactification).
Then energy applied to one invariant vector, a fixed-part lemma.

Uses/adapts our library throughout. Adapts `MumfordTate.H` extensively
(including Corner.trap_vertex and Fibers); also patterns from
MarkedSystems.Desk, SchwarzBounds.Sway. Via Shared.TensorPoly and OAI.Analysis.Harmonic.Subharmonic.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.FourierArray

open MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.H.VHS Analytic Function Set Filter _root_.Topology Metric

section Liouville

variable {X Y : Type} [TopologicalSpace X] [Plots X]
  [TopologicalSpace Y] [Plots Y]

variable {f : X → ℝ}

/-- C² subharmonic on disks. -/
def Shiny (f : X → ℝ) : Prop :=
  ∀ (p : ℂ → X) (x : ℂ), HolAt p x → Lap.Good (f ∘ p) x

-- Fill active punctures.
lemma fill {n} (s : Set (Fin n)) (g : Cn n → X)
    (hc : Continuous f) (hb : ∀ x, f x ≤ 0) (hf : Shiny f)
    (hg : ∀ᶠ y in 𝓝 0, (∀ i ∈ s, y i ≠ 0) → HolAt g y) :
    ∃ x, ∀ᶠ y in 𝓝 0, (∀ i ∈ s, y i ≠ 0) → f (g y) ≤ f x := by
  classical
  obtain ⟨r,hr,hg'⟩ := nhds_basis_closedBall.eventually_iff.mp hg
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le] at hg'
  let K := closedBall (0 : Cn n) r ∩ {y | ∀ i ∈ s, ‖y i‖ = r}
  have cp : IsCompact K := (isCompact_closedBall ..).inter_right (by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i).norm continuous_const)
  have ne : K.Nonempty := ⟨fun _ => r, by
    simp [K, pi_norm_le_iff_of_nonneg hr.le, abs_of_pos hr]⟩
  have ct : ContinuousOn (f ∘ g) K := hc.comp_continuousOn fun z hz =>
    (hg' (by simpa [pi_norm_le_iff_of_nonneg hr.le] using hz.1)
      fun i hi => norm_pos_iff.mp ((hz.2 i hi).symm ▸ hr)).continuousAt.continuousWithinAt
  obtain ⟨x,-,max⟩ := cp.exists_isMaxOn ne ct
  use g x
  suffices main : ∀ (S : Finset (Fin n)), ↑S ⊆ s →
      ∀ (y : Cn n), (∀ i, ‖y i‖ ≤ r) → (∀ i ∈ s, y i ≠ 0) →
      (∀ i ∈ s, i ∉ S → ‖y i‖ = r) → f (g y) ≤ f (g x) by
    filter_upwards [closedBall_mem_nhds (0 : Cn n) hr] with y hy pn
    exact main s.toFinset (by simp) y (by simpa [pi_norm_le_iff_of_nonneg hr.le] using hy)
      pn (fun i hi h => False.elim (h (by simpa)))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ y hy _ he
    exact max ⟨by simpa [pi_norm_le_iff_of_nonneg hr.le], by simpa using he⟩
  | @insert i S hi ih =>
    intro hs y hy pn he
    let p := fun t => update y i t
    have hp t : AnalyticAt ℂ p t := by
      refine analyticAt_pi_iff.mpr fun j => ?_
      rcases eq_or_ne j i with rfl|jne
      · simpa using! (analyticAt_id (𝕜 := ℂ) (z := t))
      · simp only [update_of_ne jne]
        exact analyticAt_const
    have p₁ {t} (ht : ‖t‖ ≤ r) (j) : ‖p t j‖ ≤ r := by
      rcases eq_or_ne j i with rfl|jne
      · simpa [p]
      · simpa [p, jne] using hy j
    have p₂ {t} (ht : t ≠ 0) : ∀ j ∈ s, p t j ≠ 0 := by
      intro j hj
      rcases eq_or_ne j i with rfl|jne
      · simpa [p]
      · simpa [p, jne] using pn j hj
    rw [← show p (y i) = y by simp [p]]
    refine Lap.punct_max (u := f ∘ (g ∘ p)) (fun t h₁ h₂ =>
      ⟨hf _ _ ((hg' (p₁ h₂) (p₂ h₁)).comp (holAt_iff.mpr (hp t))), hb _⟩)
      ?_ (pn i (hs (by simp))) (hy i)
    intro t ht
    refine ih (fun j hj => hs (Finset.mem_insert_of_mem hj)) _
      (p₁ ht.le) (p₂ (norm_pos_iff.mp (ht.symm ▸ hr))) (fun j hj h => ?_)
    rcases eq_or_ne j i with rfl|jne
    · simpa [p]
    · simpa [p, jne] using he j hj (by simp [jne, h])

lemma attained [CompactSpace Y] [Nonempty X] (j : X → Y)
    (hj : ∀ x, HolIsoAt j x) (hi : Injective j) (bc : BoundaryCharts j)
    (hc : Continuous f) (hb : ∀ x, f x ≤ 0) (hf : Shiny f) :
    ∃ x, ∀ t, f t ≤ f x := by
  obtain ⟨r, hr⟩ := hi.hasLeftInverse
  have rg {y} (hy : y ∈ range j) : HolIsoAt r y := by
    obtain ⟨x, rfl⟩ := hy
    exact (hj x).symm (Eventually.of_forall hr)
  have loc (y) : ∃ x, ∀ᶠ z in 𝓝 y, ∀ t, j t = z → f t ≤ f x := by
    obtain ⟨n,p,s,hp,rfl,hs⟩ := bc y
    obtain ⟨x,hx⟩ := fill s (r ∘ p) hc hb hf (by
      filter_upwards [hp.eventually, hs] with z hz hzs hn
      exact ((rg (hzs.mpr hn)).comp hz).holAt)
    use x
    rw [← hp.map_nhds_eq, eventually_map]
    filter_upwards [hx, hs] with z hz hs' t e
    simpa [← e, hr t] using hz (hs'.mp ⟨t,e⟩)
  choose b h using loc
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover _ (fun y _ => h y)
  obtain ⟨y,-,hy⟩ := s.exists_max_image (f ∘ b) (by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨_,h,-⟩ := mem_iUnion₂.mp (hs (mem_univ (j x)))
    exact ⟨_,h⟩)
  refine ⟨b y, fun t => ?_⟩
  obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (hs (mem_univ (j t)))
  exact (h t rfl).trans (hy z hz)

lemma plateau [CManifold X] (hf : Shiny f) (x : X) (hx : ∀ t, f t ≤ f x) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨n,e,he⟩ := CManifold.exists_dim x
  obtain ⟨r,hr,hd⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source he))
  filter_upwards [e.open_source.mem_nhds he,
    (e.continuousAt he) (closedBall_mem_nhds _ hr)] with y hy hy'
  have d : ‖e y - e x‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hy'
  let p := fun z : ℂ => e.symm (e x + z • (e y - e x))
  have good z (hz : z ∈ closedBall (0 : ℂ) 1) : Lap.Good (f ∘ p) z := by
    have l : ‖z‖ ≤ 1 := by simpa using hz
    refine hf _ _ ((e.symm.holIsoAt (hd ?_)).holAt.comp
      (holAt_iff.mpr (analyticAt_const.add (analyticAt_id.smul analyticAt_const))))
    simpa [mem_closedBall, dist_eq_norm, norm_smul] using
      (mul_le_of_le_one_left (norm_nonneg _) l).trans d
  have ct : ContinuousOn (f ∘ p) (closedBall 0 1) :=
    fun z hz => (good z hz).continuousAt.continuousWithinAt
  have low := Lap.submean zero_le_one ct (fun z hz => good z (ball_subset_closedBall hz))
  by_contra h
  have high := OAI.Analysis.Harmonic.Subharmonic.avg_lt zero_le_one (ct.mono sphere_subset_closedBall)
    (g := fun _ => f x) continuousOn_const (fun z _ => hx _) ⟨1, by simp, by
      simpa [p, e.left_inv hy] using lt_of_le_of_ne (hx y) h⟩
  simpa [Real.circleAverage_const, p, e.left_inv he] using low.trans_lt high

lemma shiny_const [CManifold X] [PreconnectedSpace X]
    (hc : Continuous f) (hf : Shiny f) (ha : ∃ x, ∀ t, f t ≤ f x) (s t : X) :
    f s = f t := by
  obtain ⟨x,hx⟩ := ha
  have cl : IsClopen {y | f y = f x} := by
    refine ⟨isClosed_eq hc continuous_const, isOpen_iff_mem_nhds.mpr ?_⟩
    intro y hy
    change f y = f x at hy
    have a := plateau hf y (by simpa [hy])
    rw [hy] at a
    exact a
  have h y : f y = f x := show y ∈ {y | f y = f x} by
    rw [cl.eq_univ ⟨x,rfl⟩]; trivial
  exact (h s).trans (h t).symm

end Liouville

open AlgebraicGeometry InnerProductSpace

variable {H : Hall}

public lemma liouville [Resolution] (F : H.Mark → ℝ)
    (hc : Continuous F) (hb : ∀ x, F x ≤ 0)
    (hi : ∀ x y, H.loc x = H.loc y → F x = F y)
    (hf : ∀ (p : ℂ → H.Mark) (z : ℂ), Glass p z → Lap.Good (F ∘ p) z)
    (x y : H.Mark) : F x = F y := by
  let π := Sp.map (algebraMap H.E H.A)
  let s := Sp.pt (algebraMap H.E ℂ)
  have : Smooth π := HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  let e : H.Pt ≃ₜ π.An s := Sol.ptHomeo ..
  have : PreconnectedSpace (π.An s) := e.surjective.denseRange.preconnectedSpace e.continuous
  have : Nonempty (π.An s) := ⟨e H.a⟩
  obtain ⟨r,hr⟩ := H.surjective.hasRightInverse
  let f := F ∘ r ∘ e.symm
  have fc : Continuous f := by
    change Continuous ((F ∘ r) ∘ _)
    refine Continuous.comp ?_ e.symm.continuous
    exact (H.covering.isQuotientMap H.surjective).continuous_iff.mpr
      (hc.congr (fun z => hi _ _ (hr _).symm))
  have shiny : Shiny f := by
    intro p z hp
    obtain ⟨g,hg,-,h⟩ := Glass.exists_lift (e.symm ∘ p) z
      (fun a => ((Sol.regAt_apply _ _).comp ((Sol.regAt_ptHomeo_symm _).comp hp)).analyticAt)
      _ (hr _)
    have eq : f ∘ p =ᶠ[𝓝 z] F ∘ g := h.mono fun _ h => hi _ _ ((hr _).trans h.symm)
    refine ⟨(hf g z hg).smooth.congr_of_eventuallyEq eq, ?_⟩
    rw [(laplacian_congr_nhds eq).self_of_nhds]
    exact (hf g z hg).nonneg
  have eq t : F t = f (e (H.loc t)) := hi _ _ (by rw [Function.comp_apply, hr, e.symm_apply_apply])
  rw [eq x, eq y]
  obtain ⟨P,_, -⟩ := Resolution.compactifyAffine π inferInstance
  have := IsProjective.isProper P.π
  exact shiny_const fc shiny
    (attained _ (P.j.holIsoAt_an P.over)
      (P.j.isOpenEmbedding_an P.over).injective (charts P s) fc (fun _ => hb _) shiny) _ _

/-! ## The price of moving -/

open Energy Laplacian

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {v : V}

lemma stopped {F : ℂ → OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Flag M} {x : ℂ} (hf : HAt F x)
    (h : (fun z => (F z).energy v) = fun _ => (F x).energy v)
    {i : ℤ} (hi : i ∈ M.steps) :
    fderiv ℝ (Energy.diff F i v) x = 0 := by
  let g (i : ℤ) := stair F i v + stair F (i+1) v
  let a (i : ℤ) := M.weight i • g i
  have hg i : ContDiffAt ℝ 2 (g i) x :=
    (c_stair hf i v).add (c_stair hf (i+1) v)
  have ha i : ContDiffAt ℝ 2 (a i) x := contDiffAt_const.smul (hg i)
  have hs : (fun z => (F z).energy v) = fun z => ∑ i ∈ M.steps, a i z := by
    simp [Flag.energy, Flag.mass_stair, a, g, stair, mul_add]
  have lp j : 0 ≤ Δ (stair F j v) x := by simpa using stair_bound hf j v 0 norm_one
  have la j : Δ (a j) x = M.weight j *
      (Δ (stair F j v) x + Δ (stair F (j + 1) v) x) := by
    rw [laplacian_smul _ (hg j),
      (c_stair hf j v).laplacian_add (c_stair hf (j+1) v)]
    rfl
  have lz : Δ (stair F i v) x = 0 := by
    have z : ∑ j ∈ M.steps, Δ (a j) x = 0 := by
      rw [← Lap.sum (fun j _ => ha j), ← hs, h, laplacian_const]
      rfl
    simp_rw [la] at z
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => mul_nonneg (M.weight_pos hj).le (add_nonneg (lp j) (lp _)))] at z
    exact ((add_eq_zero_iff_of_nonneg (lp _) (lp _)).mp
      ((mul_eq_zero.mp (z i hi)).resolve_left (M.weight_pos hi).ne')).1
  rw [lap_stair hf i v norm_one, M.r_apply, M.r_apply] at lz
  have dm := down_mem hf i v 1
  have um := up_mem hf i v 1
  have dz : down F x i v 1 = 0 := by
    by_contra hd
    have t := (F x).grade_pos dm hd
    rw [sg_prev] at t
    linarith only [lz, t, (F x).grade_nonneg um]
  have uz : up F x i v 1 = 0 := by
    by_contra hu
    have t := (F x).grade_nonneg dm
    rw [sg_prev] at t
    linarith only [lz, t, (F x).grade_pos um hu]
  refine ContinuousLinearMap.ext fun z => ?_
  rw [d_diff hf, up_one hf, uz, smul_zero, add_zero,
    ← mul_one z, ← smul_eq_mul, map_smul, dz]
  simp

/-- If a vector's energy survives monodromy, its Hodge projections don't move. -/
public lemma fixed [Resolution] {F : H.Mark → OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Flag M}
    (hf : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      {p : E → H.Mark} {x}, Glass p x → HAt (F ∘ p) x)
    (hi : ∀ x y, H.loc x = H.loc y → (F x).energy v = (F y).energy v)
    (i : ℤ) (x y : H.Mark) :
    (F x).Q i v = (F y).Q i v := by
  by_cases hv : v = 0
  · simp [hv]
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun s => by
    obtain ⟨_,t,g,p,e⟩ := exists_portal s
    exact ((Horizontal.continuousAt (hf p.glass)).comp (continuous_view t).continuousAt).congr
      ((show ∀ᶠ u in 𝓝 s, g (view t u) = u by simpa [e] using p.target).mono fun _ eq => congrArg F eq)
  have energy s t : (F s).energy v = (F t).energy v :=
    (Real.rpow_left_inj ((F s).energy_pos hv).le ((F t).energy_pos hv).le
      (neg_ne_zero.mpr M.margin_pos.ne')).mp (neg_inj.mp
      (liouville (fun z => (F z).potential v)
        ((Flag.continuous_potential hv).comp hc) (fun _ => Flag.potential_nonpos hv _)
        (fun x y h => by simp [Flag.potential, hi x y h])
        (fun _ _ h => Horizontal.potential_good (hf h) _ hv) s t))
  suffices h : ∀ j, (F x).P j v = (F y).P j v by simp [Flag.Q, h]
  intro j
  by_cases hj : j ∈ M.steps
  swap
  · rw [Flag.P_eq_P ((F x).outside (F y) hj)]
  refine ((IsLocallyConstant.iff_eventually_eq (fun u => (F u).P j v)).mpr
    ?_).apply_eq_of_preconnectedSpace x y
  intro s
  obtain ⟨_,t,g,p,e⟩ := exists_portal s
  obtain ⟨r,hr,hg⟩ := nhds_basis_closedBall.eventually_iff.mp p.glass.eventually
  filter_upwards [show ∀ᶠ u in 𝓝 s, g (view t u) = u by simpa [e] using p.target,
    (continuous_view t).continuousAt (closedBall_mem_nhds (view t s) (half_pos hr))]
    with u eq hu
  let a (z : ℂ) := g (view t s + z • (view t u - view t s))
  have good z (hz : z ∈ ball (0 : ℂ) 2) : HAt (F ∘ a) z :=
    hf ((hg (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact (mul_le_mul (mem_ball_zero_iff.mp hz).le
        (show ‖view t u - view t s‖ ≤ r / 2 by rw [← dist_eq_norm]; exact hu)
        (norm_nonneg _) (by norm_num)).trans_eq (mul_div_cancel₀ _ (by norm_num)))).comp
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const)))
  have h := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball ..).isPreconnected
    (fun z hz => ((c_diff (good z hz) j v).differentiableAt (by decide)).differentiableWithinAt)
    (fun z hz => stopped (good z hz) (funext fun _ => energy ..) hj)
    (x := 1) (y := 0) (by norm_num) (by norm_num)
  simpa [Energy.diff, a, eq, e] using h

end OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.FourierArray
