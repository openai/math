module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Packing

/-!
# Engraving sample holes

Existence and estimates. We only need the reference-metric geometry
of a `Tape`: in particular, no smoothness at seams is needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

section

variable {S : Type} [MetricSpace S]

/-- Internal-net helper, also used for nets of orbits. -/
theorem rosette [CompactSpace S] {h : ℝ} (hp : 0 < h) {Z : Type} (f : Z → S)
    (r : Z → Z → Prop) (sym : ∀ x y, r x y → r y x)
    (far : ∀ x y, r x y → h ≤ dist (f x) (f y)) :
    ∃ (ι : Type) (_ : Finite ι) (z : ι → Z),
      Pairwise (fun i j => r (z i) (z j)) ∧ ∀ x, ∃ i, ¬r x (z i) := by
  let t := maxChain r
  have m : IsMaxChain r t := maxChain_spec
  have pair : Pairwise (fun i j : t => r i j) :=
    fun i j hij => (m.isChain i.2 j.2 (Subtype.coe_injective.ne hij)).elim id (sym _ _)
  refine ⟨t, ?_, Subtype.val, pair, ?_⟩
  · obtain ⟨u, -, fin, cov⟩ := (isCompact_univ (X := S)).finite_cover_balls (half_pos hp)
    have := fin.to_subtype
    have ex (i : t) : ∃ x : u, dist (f i) x < h / 2 := by
      obtain ⟨x, hx, d⟩ := mem_iUnion₂.mp (cov (mem_univ (f i)))
      exact ⟨⟨x, hx⟩, d⟩
    choose x d using ex
    refine Finite.of_injective x fun i j e => ?_
    by_contra ne
    apply (far _ _ (pair ne)).not_gt
    calc
      _ ≤ _ := dist_triangle_right (f i) (f j) (x i)
      _ < h/2 + h/2 := add_lt_add (d i) (by rw [e]; exact d j)
      _ = _ := add_halves _
  · intro x
    by_contra! q
    have e := m.2 (m.isChain.insert (fun y hy _ => Or.inl (q ⟨y, hy⟩))) (subset_insert x t)
    have d := far x x (q ⟨x, by rw [e]; exact mem_insert _ _⟩)
    exact hp.not_ge (by simpa using d)

variable [ChartedSpace ℂ S] {ι : Type}
variable {A B h c : ℝ}

theorem Lens.weaken {t : Tile S} {r : ℝ} (l : Lens A h t r) (hab : A ≤ B) : Lens B h t r := by
  have ha := zero_lt_one.trans_le l.one_le
  have hb := ha.trans_le hab
  have hp := l.pos
  refine ⟨l.one_le.trans hab, hp, l.scale, l.source, fun s hs hs' => ?_, fun s hs hs' => ?_⟩
  · refine (closedBall_subset_closedBall ?_).trans (l.inner s hs hs')
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (rpow_down hs.le hs' ha.le hab) hp.le)
      ha hab
  · refine (l.outer s hs hs').trans (closedBall_subset_closedBall ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hab hp.le)
      (rpow_down hs.le hs' (by positivity) (one_div_le_one_div_of_le ha hab))
      (by positivity) (by positivity)

theorem Net.weaken {P : ι → Port S} (n : Net A h c P) (hab : A ≤ B) : Net B h c P where
  one_le := n.one_le.trans hab
  pos := n.pos
  rel := n.rel
  sep := fun _ _ ne =>
    (div_le_div_of_nonneg_left n.pos.le (zero_lt_one.trans_le n.one_le) hab).trans (n.sep ne)
  cover x := by
    obtain ⟨i, d⟩ := n.cover x
    exact ⟨i, d.trans (mul_le_mul_of_nonneg_right hab n.pos.le)⟩
  legal := n.legal

theorem BufferedNet.weaken {P : ι → Port S} (n : BufferedNet A h c P) (hab : A ≤ B) :
    BufferedNet B h c P := by
  have ha := zero_lt_one.trans_le n.one_le
  have hb := ha.trans_le hab
  have hp := n.pos
  have hc := n.rel.1
  refine ⟨n.toNet.weaken hab, fun i => ?_, fun i => ?_⟩
  · refine (closedBall_subset_closedBall ?_).trans (n.inner i)
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (rpow_down hc.le n.rel.2 ha.le hab) hp.le) ha hab
  · refine (n.outer i).trans (closedBall_subset_closedBall ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hab hp.le)
      (rpow_down hc.le n.rel.2 (by positivity) (one_div_le_one_div_of_le ha hab))
      (by positivity) (by positivity)

/-- A sufficiently generous constant to convert `Etch` size estimates to
`BufferedNet` size estimates, even when shrinking disks as needed in the proof
of the lower bound. -/
def loose (A : ℝ) : ℝ :=
  max A (max (A / (((16*A)⁻¹/A) ^ A)) (A * (16*A) ^ (1/A)))

theorem loose_ge (A : ℝ) : A ≤ loose A := le_max_left ..

private theorem radius_add (p : Port S) (w : ℝ) :
    (p.add w).radius = Real.exp w * p.radius := by
  rw [mul_comm]
  exact Real.exp_add _ _

theorem Etch.rescale {P : ι → Port S} (n : Etch A h c P)
    {w : ℝ} (hw : Real.exp w ∈ Icc ((16*A)⁻¹) 1) (hs : (16*A) * Real.exp w * c ≤ 1)
    (hl : Legal (puff (puff P w) (Real.log 16))) :
    BufferedNet (loose A) h c (puff P w) := by
  have ha := zero_lt_one.trans_le n.one_le
  have hp := n.pos
  have hc := n.rel.1
  have hab := loose_ge A
  have hb := ha.trans_le hab
  have nn : Net A h c (puff P w) := ⟨n.one_le, n.pos, n.rel, n.sep, n.cover, hl⟩
  refine ⟨nn.weaken hab, fun i => ?_, fun i => ?_⟩
  · obtain ⟨r, l, lo, -⟩ := n.norm i
    let t := (16*A)⁻¹ / A
    have tp : 0 < t := by unfold t; positivity
    have tl : t ≤ 1 :=
      (div_le_self (by positivity) n.one_le).trans (hw.1.trans hw.2)
    have hs' := (mul_le_of_le_one_left hc.le tl).trans n.rel.2
    refine (closedBall_subset_closedBall ?_).trans
      ((l.inner (t*c) (by positivity) hs').trans (image_mono (closedBall_subset_closedBall ?_)))
    · have high : A / t ^ A ≤ loose A := le_max_of_le_right (le_max_left ..)
      have iq : (loose A)⁻¹ ≤ t ^ A / A := by
        simpa using one_div_le_one_div_of_le (by positivity) high
      rw [Real.mul_rpow tp.le hc.le, div_eq_mul_inv]
      calc
        _ ≤ c ^ A * h * (t ^ A / A) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (rpow_down hc.le n.rel.2 ha.le hab) hp.le)
            iq (by positivity) (by positivity)
        _ = _ := by ring
    · rw [puff, radius_add]
      have hr := l.scale
      calc
        _ = (16*A)⁻¹ * (c / A * r) := by unfold t; ring
        _ ≤ _ := mul_le_mul hw.1 lo (by positivity) (by positivity)
  · obtain ⟨r, l, -, hi⟩ := n.norm i
    let q := 16*A * Real.exp w
    have qp : 0 < q := by unfold q; positivity
    have img : ((puff P w i).add (Real.log 16)).disk ⊆
        (P i).tile '' closedBall 0 (q * c * r) := by
      refine image_mono (closedBall_subset_closedBall ?_)
      rw [puff, radius_add, Real.exp_log (by norm_num : (0:ℝ) < 16), radius_add]
      calc
        _ ≤ 16 * (Real.exp w * (A * c * r)) := by gcongr
        _ = _ := by unfold q; ring
    refine (img.trans (l.outer _ (mul_pos qp hc) hs)).trans (closedBall_subset_closedBall ?_)
    have qb : q ≤ 16*A := mul_le_of_le_one_right (by positivity) hw.2
    have high : A * q ^ (1/A) ≤ loose A := calc
      _ ≤ A * (16*A) ^ (1/A) := by gcongr
      _ ≤ _ := le_max_of_le_right (le_max_right ..)
    rw [Real.mul_rpow qp.le hc.le]
    calc
      _ = A * q ^ (1/A) * h * c ^ (1/A) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right high hp.le)
        (rpow_down hc.le n.rel.2 (by positivity) (one_div_le_one_div_of_le ha hab))
        (by positivity) (by positivity)

/-- Either sampling geometry gives a stipple (when c is sufficiently small). -/
theorem stipple_of_either {P : ι → Port S} (hs : 16 * A * c ≤ 1)
    (n : Etch A h c P ∨ BufferedNet A h c P) :
    BufferedNet (loose A) h c P := by
  rcases n with n | n
  · have p : puff P 0 = P := by
      ext i
      simp [puff, Port.add]
    have ha : 1 ≤ 16*A := one_le_mul_of_one_le_of_one_le (by norm_num) n.one_le
    rw [← p]
    exact n.rescale (by rw [Real.exp_zero]; exact ⟨inv_le_one_of_one_le₀ ha, le_rfl⟩)
      (by simpa using hs) (by simpa only [p] using n.legal)
  · exact n.weaken (loose_ge _)

def bud (t : Tile S) (r c : ℝ) : Port S := ⟨t, Real.log (c * r)⟩

/-- Relative size is small enough for enlarged disks to be separated. -/
def SmallRadius (A c : ℝ) : Prop :=
  c ∈ Ioc 0 (1/16) ∧ A * (16*c) ^ (1/A) ≤ 1 / A / 3

theorem petite_eventually (ha : 0 < A) : ∀ᶠ c in 𝓝[>] 0, SmallRadius A c := by
  have ht : Tendsto (fun c => A * (16*c) ^ (1/A)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hp : 0 < 1 / A := by positivity
    have he : Tendsto (fun c => c) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [mul_zero, Real.zero_rpow hp.ne'] using
      (((he.const_mul 16).rpow_const (Or.inr hp.le)).const_mul A)
  filter_upwards [Ioc_mem_nhdsGT (by positivity : (0:ℝ) < 1/16),
    ht.eventually (gt_mem_nhds (by positivity : 0 < 1 / A / 3))]
    with c qc hc using ⟨qc, hc.le⟩

theorem bud_radius (t : Tile S) {r : ℝ} (hr : 0 < r) (hc : 0 < c) :
    (bud t r c).radius = c * r :=
  Real.exp_log (mul_pos hc hr)

theorem Lens.bud_bounds {t : Tile S} {r : ℝ}
    (l : Lens A h t r) (sm : SmallRadius A c) :
    let q := (bud t r c).add (Real.log 16)
    q.sound ∧ q.disk ⊆ closedBall (t 0) (h / A / 3) := by
  have hc := sm.1.1
  have er : ((bud t r c).add (Real.log 16)).radius = (16*c) * r := by
    rw [radius_add, Real.exp_log (by norm_num : (0:ℝ)<16), bud_radius t l.scale hc, mul_assoc]
  have hs : 16*c ≤ 1 := (le_div_iff₀' (by norm_num : (0:ℝ)<16)).mp sm.1.2
  constructor
  · rw [Port.sound, er]
    exact (closedBall_subset_closedBall (mul_le_of_le_one_left l.scale.le hs)).trans l.source
  · rw [Port.disk, er]
    refine (l.outer _ (by positivity) hs).trans (closedBall_subset_closedBall ?_)
    calc
      _ = h * (A * (16*c) ^ (1/A)) := by ring
      _ ≤ h * (1/A/3) := mul_le_mul_of_nonneg_left sm.2 l.pos.le
      _ = _ := by ring

theorem engrave (ha : 1 ≤ A) (hp : 0 < h) (sm : SmallRadius A c)
    (t : ι → Tile S) (r : ι → ℝ) (l : ∀ i, Lens A h (t i) (r i))
    (sep : Pairwise fun i j => h / A ≤ dist (t i 0) (t j 0))
    (cov : ∀ x : S, ∃ i, dist x (t i 0) ≤ A * h) :
    Etch A h c (fun i => bud (t i) (r i) c) := by
  have hac := zero_lt_one.trans_le ha
  have hc := sm.1.1
  refine ⟨⟨ha, hp, ⟨hc, sm.1.2.trans (by norm_num)⟩, sep, cov,
    ⟨fun i => ((l i).bud_bounds sm).1, fun i j hij => ?_⟩⟩, fun i => ?_⟩
  · exact (closedBall_disjoint_closedBall (lt_of_lt_of_le
      (by linarith only [div_pos hp hac]) (sep hij))).mono
      ((l i).bud_bounds sm).2 ((l j).bud_bounds sm).2
  · refine ⟨_, l i, ?_⟩
    rw [bud_radius (t i) (l i).scale hc]
    exact ⟨mul_le_mul_of_nonneg_right (div_le_self hc.le ha) (l i).scale.le,
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc.le ha) (l i).scale.le⟩

theorem exists_etch [CompactSpace S] (ht : Tape S) :
    ∃ A c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ c ∈ Ioc 0 c₀,
      ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), Etch A h c P := by
  obtain ⟨A, ha, he⟩ := ht.round
  obtain ⟨c₀, hc, sm⟩ := (nhdsGT_basis _).eventually_iff.mp
    (petite_eventually (zero_lt_one.trans_le ha))
  refine ⟨A, c₀/2, half_pos hc, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with h rd hp c hcc
  change 0 < h at hp
  obtain ⟨ι, fin, z, sep, cov⟩ := rosette hp (id : S → S) (fun x y => h ≤ dist x y)
    (fun x y hxy => (dist_comm x y) ▸ hxy) (fun _ _ => id)
  choose t r center lens using fun i => rd (z i)
  refine ⟨ι, fin, _, engrave ha hp
    (sm ⟨hcc.1, hcc.2.trans_lt (half_lt_self hc)⟩) t r lens ?_ ?_⟩
  · intro i j hij
    rw [center, center]
    exact (div_le_self hp.le ha).trans (sep hij)
  · intro x
    obtain ⟨i, hi⟩ := cov x
    exact ⟨i, by rw [center]; exact (not_le.mp hi).le.trans (le_mul_of_one_le_left hp.le ha)⟩

end

abbrev fine : Filter ℝ := 𝓝[>] 0

theorem fine_pos : ∀ᶠ h in fine, 0 < h := self_mem_nhdsWithin

theorem fine_small : Tendsto (fun h => h) fine (𝓝 0) :=
  tendsto_id.mono_right nhdsWithin_le_nhds

theorem fine_sqrt : Tendsto (fun h => √h) fine fine :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using fine_small.sqrt,
    fine_pos.mono fun _ hp => Real.sqrt_pos.mpr hp⟩

theorem tiny_pos (h : ℝ) : 0 < tiny h := Real.exp_pos _

theorem tiny_log (h : ℝ) : |Real.log (tiny h)| = 1 / √h := by
  rw [tiny, Real.log_exp, abs_neg, abs_of_nonneg (by positivity), one_div]

theorem tiny_decay (C : ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun h => C * tiny h ^ b / h ^ n) fine (𝓝 0) := by
  have t := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*n : ℕ):ℝ) b hb).comp
    (tendsto_inv_nhdsGT_zero.comp fine_sqrt) |>.const_mul C
  rw [mul_zero] at t
  refine t.congr' ?_
  filter_upwards [fine_pos] with h hp
  dsimp only [Function.comp_apply]
  rw [Real.rpow_natCast, pow_mul, inv_pow, Real.sq_sqrt hp.le,
    tiny, ← Real.exp_mul, show -(√h)⁻¹ * b = -b * (√h)⁻¹ by ring, inv_pow]
  ring

theorem tiny_eventually (C : ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∀ᶠ h in fine, C * tiny h ^ b ≤ h ^ n := by
  filter_upwards [fine_pos, (tiny_decay C hb n).eventually (ge_mem_nhds zero_lt_one)]
    with h hp hh
  exact (div_le_one (by positivity)).mp hh

theorem tiny_small : Tendsto tiny fine (𝓝 0) := by
  simpa using tiny_decay 1 zero_lt_one 0

theorem tiny_fine : Tendsto tiny fine fine :=
  tendsto_nhdsWithin_iff.mpr ⟨tiny_small, Eventually.of_forall tiny_pos⟩

theorem tiny_ok (A : ℝ) : ∀ᶠ h in fine, 16 * A * tiny h ≤ 1 := by
  simpa using tiny_eventually (16*A) zero_lt_one 0

/-- Upper radius in the reference metric for a stippled enlargement. -/
def halo (A h c : ℝ) : ℝ := A * h * c ^ (1 / A)

theorem halo_le {A h c : ℝ} (ha : 0 < A) (hp : 0 < h) (hc : c ∈ Ioc (0 : ℝ) 1) :
    halo A h c ≤ A * h :=
  mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hc.1.le hc.2 (by positivity))

theorem halo_pos {A h c : ℝ} (ha : 0 < A) (hp : 0 < h) (hc : 0 < c) :
    0 < halo A h c := by unfold halo; positivity

theorem halo_tiny {A : ℝ} (ha : 0 < A) {C : ℝ} (hc : 0 ≤ C) {D : ℝ} (hd : 0 ≤ D)
    {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∀ᶠ h in fine, C * (D * halo A h (tiny h)) ^ α ≤ h ^ n := by
  have hp : 0 < 1/A * α := by positivity
  filter_upwards [tiny_eventually (C*(D*A)^α) hp n, fine_pos, fine_small.eventually
    (ge_mem_nhds zero_lt_one)] with h hh h0 h1
  have ht := tiny_pos h
  calc
    _ ≤ C * (D * (A * tiny h ^ (1/A))) ^ α := by
      unfold halo
      gcongr
      exact mul_le_of_le_one_right ha.le h1
    _ = C * (D*A)^α * tiny h ^ (1/A * α) := by
      rw [← mul_assoc D, Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_mul ht.le, ← mul_assoc]
    _ ≤ _ := hh

section
variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]

theorem fine_etch [CompactSpace S] (ht : Tape S) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ h in fine,
      ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), Etch A h (tiny h) P := by
  obtain ⟨A, c, hc, he⟩ := exists_etch ht
  obtain ⟨h, hh⟩ := he.exists
  obtain ⟨_, _, _, n⟩ := hh c ⟨hc, le_rfl⟩
  refine ⟨A, n.one_le, ?_⟩
  filter_upwards [he, tiny_fine.eventually (Ioc_mem_nhdsGT hc)] with h eh ch
  exact eh _ ch

theorem fine_stipple [CompactSpace S] (ht : Tape S) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ h in fine,
      ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), BufferedNet A h (tiny h) P := by
  obtain ⟨A, ha, he⟩ := fine_etch ht
  refine ⟨_, ha.trans (loose_ge A), ?_⟩
  filter_upwards [he, tiny_ok A] with h e ok
  obtain ⟨ι, fin, P, n⟩ := e
  exact ⟨ι, fin, P, stipple_of_either ok (.inl n)⟩

theorem fine_loaded [CompactSpace S] (A : ℝ) :
    ∀ᶠ h in fine, ∀ {c : ℝ} {ι : Type} {P : ι → Port S}, Net A h c P → Loaded P := by
  let := ChartedSpace.locallyPathConnectedSpace ℂ S
  obtain ⟨δ, hp, hd⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := S))
    (fun _ => isOpen_connectedComponent)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
  have t := fine_small.const_mul A
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds hp)] with h hh c ι P n x
  obtain ⟨y, hy⟩ := hd x (mem_univ _)
  obtain ⟨i, hi⟩ := n.cover x
  refine ⟨i, ?_⟩
  rw [← connectedComponent_eq (hy (mem_ball_self hp))]
  exact hy (by rw [mem_ball, dist_comm]; exact hi.trans_lt hh)

theorem counted (ht : Tape S) {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in fine, ∀ {c : ℝ} {ι : Type} [Finite ι] {P : ι → Port S},
      Net A h c P → (Nat.card ι : ℝ) * h ^ 2 ≤ C := by
  obtain ⟨B, e⟩ := ht.pack
  have t : Tendsto (fun h => h / A) fine fine :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using fine_small.div_const A,
      fine_pos.mono fun _ hp => div_pos hp ha⟩
  refine ⟨max (B * A^2) 1, zero_lt_one.trans_le (le_max_right ..), ?_⟩
  filter_upwards [t.eventually e] with h hh c ι fin P n
  refine le_max_of_le_left ((div_le_iff₀ (sq_pos_of_pos ha)).mp ?_)
  rw [mul_div_assoc, ← div_pow]
  exact hh ι fin _ n.sep

/-- A typical negligible remainder, already multiplied by cardinality. -/
theorem dust (ht : Tape S) {A : ℝ} (ha : 0 < A) {D : ℝ} (hd : 0 ≤ D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in fine, ∀ {c : ℝ} {ι : Type} [Finite ι] {P : ι → Port S},
      Net A h c P → D * ((Nat.card ι : ℝ) * h^3) < ε := by
  obtain ⟨C, -, hc⟩ := counted ht ha
  have t := (fine_small.const_mul C).const_mul D
  rw [mul_zero, mul_zero] at t
  filter_upwards [hc, t.eventually (gt_mem_nhds he)] with h ch hh c ι fin P n
  rw [pow_succ h 2, ← mul_assoc (Nat.card ι : ℝ)]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ch n) n.pos.le) hd) hh

end

abbrev widening : ℝ := Real.log 16
abbrev surcharge : ℝ := Real.pi / Real.log 2

theorem widening_pos : 0 < widening := Real.log_pos (by norm_num)
theorem surcharge_pos : 0 < surcharge := div_pos Real.pi_pos (Real.log_pos (by norm_num))

theorem sum_le_card {ι : Type*} [Finite ι] {f : ι → ℝ} {C : ℝ} (h : ∀ i, f i ≤ C) :
    (∑' i, f i) ≤ (Nat.card ι : ℝ) * C := by
  let := Fintype.ofFinite ι
  simpa [tsum_fintype, Nat.card_eq_fintype_card] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

section
variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
  {A h c : ℝ} {ι : Type} {P : ι → Port S}
  {X : Type*} [MetricSpace X]

theorem BufferedNet.dist_halo (n : BufferedNet A h c P) (i : ι) {x : S}
    (hx : x ∈ ((P i).add widening).disk) : dist x (P i).center ≤ halo A h c :=
  n.outer i hx

theorem BufferedNet.near (n : BufferedNet A h c P) (i : ι) {x y : S}
    (hx : x ∈ ((P i).add widening).disk) (hy : y ∈ ((P i).add widening).disk) :
    dist x y ≤ 2 * halo A h c :=
  (dist_triangle_right _ _ _).trans ((add_le_add (n.dist_halo i hx) (n.dist_halo i hy)).trans_eq
    (two_mul _).symm)

theorem BufferedNet.diameter (n : BufferedNet A h c P)
    {C α : ℝ≥0} {f : S → X} (hf : HolderWith C α f) (i : ι) :
    diam (f '' ((P i).add widening).disk) ≤ C * (2 * halo A h c) ^ (α : ℝ) := by
  have hp := halo_pos (zero_lt_one.trans_le n.one_le) n.pos n.rel.1
  refine diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact hf.dist_le_of_le (n.near i hx hy)

theorem BufferedNet.penalty_le [Finite ι] (n : BufferedNet A h c P)
    {C α : ℝ≥0} {f : S → X} (hf : HolderWith C α f) :
    penalty P f ≤ surcharge * ((Nat.card ι : ℝ) * (C * (2 * halo A h c) ^ (α : ℝ)) ^ 2) :=
  mul_le_mul_of_nonneg_left
    (sum_le_card (fun i => pow_le_pow_left₀ diam_nonneg (n.diameter hf i) 2)) surcharge_pos.le

theorem penalty_tiny (ht : Tape S) (ha : 0 < A) (C : ℝ≥0)
    {α : ℝ≥0} (hα : 0 < α) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in fine, ∀ {ι : Type} [Finite ι] {P : ι → Port S}, BufferedNet A h (tiny h) P →
      ∀ {f : S → X}, HolderWith C α f → penalty P f < ε := by
  filter_upwards [dust ht ha surcharge_pos.le he,
    halo_tiny ha C.coe_nonneg zero_le_two (NNReal.coe_pos.mpr hα) 3,
    fine_small.eventually (ge_mem_nhds zero_lt_one)] with h dh vh h1 ι fin P n f hf
  refine lt_of_le_of_lt ((n.penalty_le hf).trans ?_) (dh n.toNet)
  apply mul_le_mul_of_nonneg_left _ surcharge_pos.le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hp := halo_pos ha n.pos n.rel.1
  refine (pow_le_pow_left₀ (by positivity) vh 2).trans ?_
  rw [sq]
  exact mul_le_of_le_one_right (pow_nonneg n.pos.le _) (pow_le_one₀ n.pos.le h1)

theorem penalty_iter (ht : Tape S) (ha : 0 < A) (C : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ c in fine, ∀ᶠ h in fine, ∀ {ι : Type} [Finite ι] {P : ι → Port S}, BufferedNet A h c P →
      ∀ {f : S → X}, LipschitzWith C f → penalty P f < ε := by
  obtain ⟨B, -, count⟩ := counted ht ha
  have ex := one_div_pos.mpr ha
  have t := (((fine_small.rpow_const (Or.inr ex.le)).const_mul (C * 2 * A)).pow 2
    |>.const_mul B).const_mul surcharge
  simp only [Real.zero_rpow ex.ne', mul_zero, zero_pow (by decide : 2 ≠ 0)] at t
  filter_upwards [t.eventually (gt_mem_nhds he)] with c hc
  filter_upwards [count] with h hh ι fin P n f hf
  refine lt_of_le_of_lt ((n.penalty_le hf.holderWith).trans ?_) hc
  apply mul_le_mul_of_nonneg_left _ surcharge_pos.le
  rw [NNReal.coe_one, Real.rpow_one, halo]
  calc
    _ = ((Nat.card ι : ℝ) * h ^ 2) * (C * 2 * A * c ^ (1/A)) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hh n.toNet) (sq_nonneg _)

end
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
