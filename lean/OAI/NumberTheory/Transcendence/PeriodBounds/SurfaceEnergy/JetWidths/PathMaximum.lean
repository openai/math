module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.EnergySum
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Coordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit Filter JetCost
open scoped Topology Kronecker

open Set Metric Disk
open scoped ComplexConjugate

variable {S ι : Type} [TopologicalSpace S] {U : Ultrafilter ι} {K O : Set S}

private lemma gain {v : Menu U → ℝ} (hv : Subm v) (a : ℂ)
    {σ r M : ℝ} (hσ : 0 < σ)
    (cap : ∀ m, v m + σ * ‖a + r * m.loc‖ ^ 2 ≤ M) :
    v .mid + σ * ‖a‖ ^ 2 ≤ M - σ * r ^ 2 := by
  let f (z : ℂ) := r * z * conj a
  have hf z : AnalyticAt ℂ f z := by unfold f; fun_prop
  have sub : Subm fun m : Menu U => (f m.loc).re :=
    .of_subharmonicLimit (f := fun _ z => (f z).re)
      (fun _ => SubharmonicLimit.of_subharmonic (OAI.Analysis.Harmonic.Subharmonic.harmonicOnNhd fun z _ => (hf z).harmonicAt_re))
      (fun m => (Complex.continuous_re.tendsto _).comp
        ((hf _).continuousAt.tendsto.comp m.tendsto_loc))
  have key := (hv.add (sub.mul (show 0 < σ * 2 by positivity))).le_const
    (c := M - σ * (‖a‖ ^ 2 + r ^ 2)) fun z => by
      have h := cap (.edge z)
      rw [add_comm a, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
        Complex.normSq_eq_norm_sq a, Complex.normSq_eq_norm_sq] at h
      have hz : ‖(Menu.edge (U := U) z).loc‖ = 1 := Circle.norm_coe _
      rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
      unfold f; linarith only [h]
  simp [f, Menu.loc] at key
  linarith only [key]

private lemma tilted_mp {T : Type} (base : T → S) (height : S → ℂ)
    (hK : IsCompact K) (hc : ContinuousOn height K) (mem : ∀ a, base a ∈ K)
    (price : T → ℝ) (bd : BddAbove (Set.range price))
    (rim : ∀ x ∈ K, x ∉ O → ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ a, base a = y → price a ≤ ε)
    (core : ∀ x ∈ K, x ∈ O → ∃ r : ℝ, 0 < r ∧
      ∀ᶠ y in 𝓝 x, ∀ a, base a = y →
        ∃ g : Menu U → T, g .mid = a ∧ Subm (price ∘ g) ∧
          ∀ m, height (base (g m)) = height y + r * m.loc)
    (a : T) : price a ≤ 0 := by
  by_contra! p
  have pal : 0 < price a / 4 := by positivity
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn (hc.norm.pow 2)).bddAbove
  have ev : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨σ, hσ, small⟩ : ∃ σ : ℝ, 0 < σ ∧ σ * B < price a / 4 :=
    (ev.and
      (((tendsto_id'.mpr nhdsWithin_le_nhds).mul_const B).eventually
        (gt_mem_nhds (by simpa using pal)))).exists
  let cash b := price b + σ * ‖height (base b)‖ ^ 2
  have low (b) : cash b ≤ price b + price a / 4 :=
    add_le_add le_rfl <| le_trans
      (mul_le_mul_of_nonneg_left (hB ⟨_, mem b, rfl⟩) hσ.le) small.le
  let M := ⨆ b, cash b
  obtain ⟨C, hC⟩ := bd
  have bound : BddAbove (Set.range cash) :=
    ⟨_, by rintro _ ⟨b, rfl⟩; exact le_trans (low b) (add_le_add (hC ⟨b, rfl⟩) le_rfl)⟩
  have peak : price a ≤ M := le_trans
    (show price a ≤ cash a by unfold cash; exact le_add_of_nonneg_right (by positivity))
    (le_ciSup bound a)
  have key : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x ∈ K, ∀ b, base b = x → cash b ≤ M - δ := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    by_cases ho : x ∈ O
    · obtain ⟨r, hr, h⟩ := core x hx ho
      have pos : 0 < σ * r^2 := by positivity
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds pos),
        continuous_snd.continuousAt.eventually h] with z d hz b e
      obtain ⟨g, rfl, sub, hg⟩ := hz b e
      have q := gain sub (height z.2) hσ (r := r) (M := M) fun m => by
        rw [← hg]; exact le_ciSup bound (g m)
      rw [← e] at q
      exact le_trans q (sub_le_sub_left d.le _)
    · filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds pal),
        continuous_snd.continuousAt.eventually (rim x hx ho _ pal)] with z d hz b e
      change z.1 < _ at d
      linarith only [hz b e, d, low b, peak, p]
  obtain ⟨δ, hd, cap⟩ := (ev.and (key.filter_mono nhdsWithin_le_nhds)).exists
  let : Nonempty T := ⟨a⟩
  exact (sub_lt_self M hd).not_ge <| ciSup_le fun b => cap _ (mem b) b rfl

local notation "D" => closedBall (0 : ℂ) 1

variable [ChartedSpace ℂ S]

/-- Bright on every holomorphic disk. -/
structure Glow [Sound] [HasCellAction] [Stabilize.{1,1}] {W : Env ι} {X : ThermalReg W.thermalScale}
    (u : S → Cell W X) (O : Set S) : Prop where
  continuous : Continuous u
  disk {g : ℂ → S} (hg : ∀ z ∈ D, HolAt g z) (go : MapsTo g D O) :
    Bright (fun m => u (g m.loc))

@[ext] private structure Visit (U : Ultrafilter ι) (K : Set S) where
  base : S
  path : ι → S
  mem : base ∈ K
  range i : path i ∈ K
  tendsto : Tendsto path U (𝓝 base)

/-- Family of disks over the visiting path and the limit. -/
private structure Fan (a : Visit U K) (O : Set S) where
  g : ℂ → S
  rows : ι → ℂ → S
  base : g 0 = a.base
  path i : rows i 0 = a.path i
  inK : MapsTo g D K
  inO : MapsTo g D O
  mem i : MapsTo (rows i) D K
  hol : ∀ z ∈ D, HolAt g z
  hol_rows : ∀ᶠ i in U, ∀ z ∈ D, HolAt (rows i) z
  tendsto (m : Menu U) : Tendsto (fun i => rows i (m.arg i)) U (𝓝 (g m.loc))

private def Fan.visit {a : Visit U K} (p : Fan a O) (m : Menu U) : Visit U K :=
  ⟨_, _, p.inK m.mem_loc, fun i => p.mem i (m.mem i), p.tendsto m⟩

private lemma Fan.mid {a : Visit U K} (p : Fan a O) :
    p.visit .mid = a := by
  apply Visit.ext p.base
  exact funext p.path

private lemma fan [IsSurface S] {height : S → ℂ} {x : S}
    (hx : K ∩ O ∈ 𝓝 x) (hc : MeromorphicJets.Coord height x) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ a : Visit U K, a.base = y →
      ∃ p : Fan a O, ∀ z ∈ D, height (p.g z) = height y + r * z := by
  classical
  obtain ⟨c, hx', rfl⟩ := hc.tile
  have hm := c.map_target hx'
  obtain ⟨s, hs, sub⟩ := nhds_basis_closedBall.mem_iff.mp <| inter_mem
    (c.open_source.mem_nhds hm) ((c.continuousAt hm).preimage_mem_nhds (by rwa [c.right_inv hx']))
  let r := s / 2
  have hr : 0 < r := by unfold r; positivity
  let good y := y ∈ c.target ∧ dist (c.symm y) (c.symm x) < r
  let param (y : S) (z : ℂ) := c.symm y + r * z
  let move y := c ∘ param y
  have small {y} (hy : good y) {z} (hz : z ∈ D) := sub
    (show param y z ∈ closedBall (c.symm x) s by
      apply mem_closedBall.mpr
      refine (dist_triangle _ (c.symm y) _).trans ?_
      unfold param
      rw [dist_self_add_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have : ‖z‖ ≤ 1 := by simpa using hz
      nlinarith only [mul_le_mul_of_nonneg_left this hr.le, hy.2, show r = s / 2 from rfl])
  have zero {y} (hy : good y) : move y 0 = y := by simp [move, param, c.right_inv hy.1]
  have hol {y} (hy : good y) z (hz : z ∈ D) : HolAt (move y) z :=
    (c.hol (small hy hz).1).comp _ (holAt_iff_analyticAt.mpr (by unfold param; fun_prop))
  have near : ∀ᶠ y in 𝓝 x, good y :=
    (c.open_target.eventually_mem hx').and <|
      (c.continuousAt_symm hx').eventually (ball_mem_nhds _ hr)
  refine ⟨r, hr, ?_⟩
  filter_upwards [near, eventually_eventually_nhds.mpr near] with y hy nb a rfl
  have path := a.tendsto.eventually nb
  let rows i := if good (a.path i) then move (a.path i) else fun _ => a.path i
  refine ⟨⟨move a.base, rows, zero hy, ?_, fun _ hz => (small hy hz).2.1,
    fun _ hz => (small hy hz).2.2, ?_, hol hy, ?_, ?_⟩, fun z hz =>
    c.left_inv (small hy hz).1⟩
  · intro i
    unfold rows
    split
    · exact zero ‹_›
    · rfl
  · intro i
    unfold rows
    split
    · exact fun _ hz => (small ‹_› hz).2.1
    · exact fun _ _ => a.range _
  · filter_upwards [path] with i h
    simpa only [rows, ite_eq_left h] using hol h
  · intro m
    have t : Tendsto (fun i => param (a.path i) (m.arg i)) U
        (𝓝 (param a.base m.loc)) :=
      ((c.continuousAt_symm hy.1).tendsto.comp a.tendsto).add (m.tendsto_loc.const_mul _)
    refine ((c.continuousAt (small hy m.mem_loc).1).tendsto.comp t).congr' ?_
    filter_upwards [path] with i h
    simp only [rows, ite_eq_left h]; rfl

variable [Sound] [HasCellAction] [Stabilize.{1,1}] {W : Env ι} {X Y : ThermalReg W.thermalScale}
variable {u : S → Cell W X} {v : S → Cell W Y}

lemma sends_mp [IsSurface S] [HasInterchange]
    (hK : IsCompact K) (inside : ∀ x ∈ K, x ∈ O → K ∩ O ∈ 𝓝 x)
    {height : S → ℂ} (hc : ∀ x ∈ K, MeromorphicJets.Coord height x)
    (hu : Glow u O) (hv : Glow v O)
    (L : S → PMat Y X)
    (hol : ∀ᶠ i in W.U, ∀ x ∈ K, ∀ j k, HolAt (fun y => L y i j k) x)
    (peer : ComparableDims W.thermalScale X Y) {r : ℝ}
    (fare : ∀ z : ι → S, (∀ i, z i ∈ K) → Fare W.thermalScale (fun i => L (z i) i) r)
    (rim : ∀ x ∈ K, x ∉ O → ∀ᶠ y in 𝓝 x, ∀ z : ι → S,
      (∀ i, z i ∈ K) → Tendsto z W.U (𝓝 y) → Sends (u x) (v x) (fun i => L (z i) i))
    {z : ι → S} {x : S} (hz : ∀ i, z i ∈ K) (hx : Tendsto z W.U (𝓝 x)) :
    Sends (u x) (v x) (fun i => L (z i) i) := by
  let first : Visit W.U K := ⟨x, z, hK.isClosed.mem_of_tendsto hx
    (Eventually.of_forall hz), hz, hx⟩
  let mat (a : Visit W.U K) i := L (a.path i) i
  let price a := leak (u (Visit.base a)) (v a.base) (mat a)
  have easy a : Easy X Y (mat a) := ⟨peer, _, fare _ a.range⟩
  let distFn (b : Cell W X) (c : Cell W Y) (y : S) :=
    W.ratio X.bulk Y.bulk * dist (u y) b + dist (v y) c
  have cont b c : Continuous (distFn b c) :=
    (continuous_const.mul (hu.continuous.dist continuous_const)).add
      (hv.continuous.dist continuous_const)
  have cost (a) {b c} (h : Sends b c (mat a)) : price a ≤ distFn b c a.base := by
    have key := (easy a).leak_dist (u a.base) b (v a.base) c
    rw [(easy a).leak_zero_iff.mpr h, sub_zero] at key
    exact (le_abs_self _).trans key
  refine (easy first).leak_zero_iff.mp (le_antisymm (tilted_mp (U := W.U) (O := O)
    Visit.base height hK
    (fun x hx => (hc x hx).1.continuousAt.continuousWithinAt)
    Visit.mem price ?_ ?_ ?_ first) ((easy first).leak_nonneg ..))
  · obtain ⟨C, hC⟩ := (hK.image (cont (cellO W X) (shift (cellO W Y) r))).bddAbove
    refine ⟨C, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact le_trans (cost a (Sends.origin peer (fare _ a.range))) (hC ⟨_, a.mem, rfl⟩)
  · intro x hx no ε pos
    have small := (cont (u x) (v x) |>.tendsto x).eventually
      (gt_mem_nhds (by simpa [distFn] using pos))
    filter_upwards [rim x hx no, small] with y h near a rfl
    exact le_trans (cost a (h _ a.range a.tendsto)) near.le
  · intro x hx ho
    obtain ⟨s, pos, near⟩ := fan (U := W.U) (inside _ hx ho) (hc x hx)
    refine ⟨s, pos, ?_⟩
    filter_upwards [near] with y h a e
    obtain ⟨p, hp⟩ := h a e
    have hg : Gleam X Y (mat ∘ p.visit) := by
      apply Gleam.of_eventually (f := fun i w => L (p.rows i w) i)
        (fun m => easy _) _ (fun _ => Eventually.of_forall fun _ => rfl)
      filter_upwards [hol, p.hol_rows] with i hi hrows j k
      apply DifferentiableOn.diffContOnCl_ball
      intro z hz
      exact (holAt_iff_analyticAt.mp ((hi _ (p.mem i hz) j k).comp _ (hrows z hz)))
        |>.differentiableAt.differentiableWithinAt
      exact Set.Subset.rfl
    exact ⟨p.visit, p.mid,
      (hu.disk p.hol p.inO).subm_leak (hv.disk p.hol p.inO) hg,
      fun m => hp _ m.mem_loc⟩

lemma Glow.const (x : Cell W X) : Glow (fun _ => x) O :=
  ⟨continuous_const, fun _ _ => .const _⟩

lemma Glow.shifted (hu : Glow u O) (s : ℝ) : Glow (fun y => shift (u y) s) O :=
  ⟨continuous_shift_comp hu.continuous continuous_const,
    fun h k => (hu.disk h k).vary (.const _)⟩

lemma Glow.more [HasInterchange] (hu : Glow u O) (p : ι → ℕ+) :
    Glow (fun y => copies p (u y)) O :=
  ⟨(isometry_pack_right _).continuous.comp hu.continuous,
    fun h k => (hu.disk h k).pack (.const _)⟩

lemma glow_filled [IsSurface S] [HasInterchange] [Window.Supports]
    {J : Type} {P : J → Port S} {Z : Type*} [MetricSpace Z] [WSpace Z] [DiskSpace Z]
    {loc : Z → Cell W X} {a : J → Z} {f : S → Z} {R : ℝ}
    (h : Venue loc R) (hf : Filled P a f) :
    Glow (loc ∘ f) (ocean P) where
  continuous := h.isometry.continuous.comp hf.continuous
  disk hg ho := by
    have w := hf.weakHarmonic.pull_hol hg ho
    obtain ⟨u, hu⟩ := (weakHarmonic_disk (weakHarmonic_iff_wHolo.mpr w)).1
    have e := w.center id ⟨continuousOn_id, differentiableOn_id⟩ (mapsTo_id _) u
      (fun z => (hu z).symm)
    apply (h.bright u).congr
    intro m
    cases m with
    | mid => exact congrArg loc e
    | edge z => exact congrArg loc (hu _).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths
