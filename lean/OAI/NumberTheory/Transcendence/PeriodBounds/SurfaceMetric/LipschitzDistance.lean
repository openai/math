module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MetricDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PolynomialGrowth

/-!
# Local Lipschitz bounds and the induced distance

BondDomination in one tile, `LipAt` and Lipschitz.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal Manifold

section

variable {A B : Type*} {l : Filter A} {a b c : A → ℝ} {K L : ℝ}

theorem Tilt.replace (h : Tilt l a b K)
    (bc : Tilt l b c L) (cb : Tilt l c b L⁻¹) (L0 : 0 < L) :
    Tilt l a c (K * L) := by
  rcases le_or_gt 0 K with hk|hk
  · exact h.trans bc hk
  intro C hC
  -- negative K: if C<0 use lower, else upper (no sign on c).
  rcases lt_trichotomy C 0 with h0|rfl|h0
  · have hc : K < C * L⁻¹ := by rwa [← div_eq_mul_inv, lt_div_iff₀ L0]
    obtain ⟨R,hR,hR'⟩ := exists_between hc
    filter_upwards [h _ hR, cb (R / C) (by rwa [gt_iff_lt, lt_div_iff_of_neg h0, mul_comm])]
      with x hx hx'
    refine hx.trans ?_
    rw [← mul_div_cancel₀ R h0.ne, mul_assoc]
    exact mul_le_mul_of_nonpos_left hx' h0.le
  · simpa using h 0 hk
  · simpa using (h.mono hk.le).trans bc le_rfl C (by simpa)

theorem Tilt.replace_iff (bc : Tilt l b c L) (cb : Tilt l c b L⁻¹) (L0 : 0 < L) :
    Tilt l a b K ↔ Tilt l a c (K * L) :=
  ⟨fun h => h.replace bc cb L0, fun h => by
    simpa [mul_assoc, L0.ne'] using h.replace cb (by simpa) (inv_pos.mpr L0)⟩

theorem tilt_map (f : B → A) (m : Filter B) :
    Tilt (map f m) a b K ↔ Tilt m (fun x => a (f x)) (fun x => b (f x)) K := Iff.rfl

end

namespace ConformalMetric

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  [TopologicalSpace T]

section

variable (g : ConformalMetric S)

omit [IsSurface S] in
@[simp] theorem d_self (x : S) : g.d x x = 0 := by simp [d]
omit [IsSurface S] in
theorem d_nonneg (x y : S) : 0 ≤ g.d x y := ENNReal.toReal_nonneg
omit [IsSurface S] in
theorem d_comm (x y : S) : g.d x y = g.d y x := by rw [d,d,g.ed_comm]

theorem d_upper (c : Tile S) {z : ℂ} (hz : z ∈ c.source) :
    Tilt (𝓝 (z,z)) (fun p => g.d (c p.1) (c p.2)) (fun p => dist p.1 p.2)
      (g.stretch c z) := by
  intro C hC
  have : 0 < C := (g.pos c hz).trans hC
  filter_upwards [g.ed_upper c hz hC] with p hp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem d_lower (c : Tile S) {z : ℂ} (hz : z ∈ c.source) :
    Tilt (𝓝 (z,z)) (fun p => dist p.1 p.2) (fun p => g.d (c p.1) (c p.2))
      (g.stretch c z)⁻¹ := by
  intro C hC
  have hp := g.pos c hz
  have hc : 0 < C := (inv_pos.mpr hp).trans hC
  have h : C⁻¹ < g.stretch c z := (inv_lt_comm₀ hc hp).mpr hC
  obtain ⟨R,hR⟩ := exists_gt (g.stretch c z)
  filter_upwards [g.ed_lower c hz h, g.ed_upper c hz hR] with p hp hp'
  exact (inv_mul_le_iff₀ hc).mp ((ENNReal.ofReal_le_iff_le_toReal
    (hp'.trans_lt ENNReal.ofReal_lt_top).ne).mp hp)

section preconnected

variable [PreconnectedSpace S]

theorem d_triangle (x y z : S) : g.d x z ≤ g.d x y + g.d y z := by
  let := g.metricSpace
  exact dist_triangle x y z

theorem d_pos {x y} : 0 < g.d x y ↔ x ≠ y := by
  let := g.metricSpace
  exact (dist_pos : 0 < dist x y ↔ _)

theorem continuous_d : Continuous (Function.uncurry g.d) := by
  let := g.metricSpace
  exact continuous_dist

theorem ofReal_d (x y) : ENNReal.ofReal (g.d x y) = g.ed x y :=
  ENNReal.ofReal_toReal (g.ed_ne_top x y)

end preconnected
end

section BondDomination

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {g : ConformalMetric S} {p : T → S} {f : T → X} {x : T} {K L : ℝ}

section
omit [IsSurface S]

theorem tension_iff : g.BondDomination p f x K ↔ Tilt (𝓝 (x,x))
    (fun a => dist (f a.1) (f a.2)) (fun a => g.d (p a.1) (p a.2)) K := Iff.rfl

theorem BondDomination.tilt (h : g.BondDomination p f x K) : Tilt (𝓝 (x,x))
    (fun a => dist (f a.1) (f a.2)) (fun a => g.d (p a.1) (p a.2)) K := h

theorem BondDomination.mono (h : g.BondDomination p f x K) (hk : K ≤ L) : g.BondDomination p f x L := h.tilt.mono hk

theorem BondDomination.congr (h : g.BondDomination p f x K) {p' f'}
    (hp : p =ᶠ[𝓝 x] p') (hf : f =ᶠ[𝓝 x] f') : g.BondDomination p' f' x K := by
  apply h.tilt.congr <;> rw [nhds_prod_eq] <;>
    filter_upwards [tendsto_fst.eventually (hp.and hf), tendsto_snd.eventually (hp.and hf)]
      with a ha hb
  · rw [ha.2, hb.2]
  · rw [ha.1, hb.1]

variable {U : Type} [TopologicalSpace U] {q : U → T} {u : U}

theorem BondDomination.pre (h : g.BondDomination p f (q u) K) (hq : ContinuousAt q u) :
    g.BondDomination (p ∘ q) (f ∘ q) u K :=
  h.tilt.comp (hq.prodMap_nhds hq)

theorem tension_pre_iff (hq : map q (𝓝 u) = 𝓝 (q u)) :
    g.BondDomination (p ∘ q) (f ∘ q) u K ↔ g.BondDomination p f (q u) K := by
  rw [tension_iff, tension_iff, nhds_prod_eq, nhds_prod_eq, ← hq, prod_map_map_eq, tilt_map]
  rfl

theorem BondDomination.post (h : g.BondDomination p f x K) {F : X → Y} (hL : 0 ≤ L)
    (hF : ∀ a b, dist (F a) (F b) ≤ L * dist a b) :
    g.BondDomination p (F ∘ f) x (L * K) := by
  refine Tilt.trans ?_ h.tilt hL
  exact Tilt.of_le (Eventually.of_forall fun _ => hF ..) (fun _ => dist_nonneg)

theorem BondDomination.nonexp (h : g.BondDomination p f x K) {F : X → Y}
    (hF : ∀ a b, dist (F a) (F b) ≤ dist a b) :
    g.BondDomination p (F ∘ f) x K :=
  h.tilt.weaken (Eventually.of_forall fun _ => hF ..)

theorem tension_const (g : ConformalMetric S) (p : T → S) (y : X) (x : T) :
    g.BondDomination p (fun _ => y) x 0 :=
  Tilt.of_le (by simp) (fun _ => g.d_nonneg ..)

end

theorem tension_tile (c : Tile S) {z} (hz : z ∈ c.source) {f : ℂ → X} :
    g.BondDomination c f z K ↔ Pitch f z (K * g.stretch c z) :=
  (g.d_upper c hz).replace_iff (g.d_lower c hz) (g.pos c hz)

theorem tension_id {f : S → X} {x : S} :
    g.BondDomination id f x K ↔ g.LipAt f x K := by
  obtain ⟨c,hc,rfl⟩ := Tile.exists_center x
  rw [← tension_pre_iff (c.map_nhds_eq hc), Function.id_comp,
    tension_tile c hc, lipAt_iff g c hc]

theorem BondDomination.continuousAt (h : g.BondDomination p f x K) (hp : ContinuousAt p x) :
    ContinuousAt f x := by
  obtain ⟨C,hC⟩ := exists_gt K
  have t : Tendsto (fun y => C * g.d (p y) (p x)) (𝓝 x) (𝓝 0) := by
    simpa [d] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((g.tendsto_ed (p x)).comp hp)).const_mul C
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg)
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (h _ hC)) t)

variable [ChartedSpace ℂ T]

theorem tension_pitch (hp : Hol p) (he : IsLocalHomeomorph p)
    (c : Tile T) {z} (hz : z ∈ c.source) :
    g.BondDomination p f (c z) K ↔ Pitch (f ∘ c) z (K * g.speed (p ∘ c) z) := by
  obtain ⟨d,hd,hz',-⟩ := c.exists_post hp he hz
  rw [← tension_pre_iff (c.map_nhds_eq hz), ← hd, tension_tile d hz', speed_stretch g d hz']

variable [IsSurface T]

theorem Pull.tension {g' : ConformalMetric T} (a : g'.Pull g p) (hp : Hol p)
    (he : IsLocalHomeomorph p) :
    g.BondDomination p f x K ↔ g'.LipAt f x K := by
  obtain ⟨c,hc,rfl⟩ := Tile.exists_center x
  rw [tension_pitch hp he c hc, lipAt_iff g' c hc, (pull_iff hp).mp a c _ hc]

theorem BondDomination.nonneg (h : g.BondDomination p f x K) (hp : Hol p)
    (he : IsLocalHomeomorph p) : 0 ≤ K :=
  (((g.pullback_pull p hp he).tension hp he).mp h).nonneg

theorem Pull.ed_le {g' : ConformalMetric T} (a : g'.Pull g p) (hp : Hol p) (x y : T) :
    g.ed (p x) (p y) ≤ g'.ed x y := by
  refine iSup₂_le fun f hf => g'.le_ed (f := f ∘ p) ?_ x y
  intro z
  obtain ⟨c,hc,rfl⟩ := Tile.exists_center z
  rw [lipAt_iff g' c hc, (pull_iff hp).mp a c _ hc]
  exact (hf _).pitch ((hp _).comp 0 (c.hol hc))

private theorem hold_left {A : Type*} [TopologicalSpace A]
    (a b : A → A → ℝ) {x : A}
    (h : Tilt (𝓝 (x,x)) (fun p => a p.1 p.2) (fun p => b p.1 p.2) K) :
    Tilt (𝓝 x) (a x) (b x) K :=
  h.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)

/-- Under a continuous envelope, pointwise slope bounds suffice.
Thus "local Lipschitz constant" could also be read pointedly
(here as usual, a bound on a limsup is expressed directly, with
arbitrarily slightly greater constants). -/
theorem tension_pointed (hp : Hol p) (he : IsLocalHomeomorph p)
    {P : T → ℝ} (hP : Continuous P) :
    (∀ x, g.BondDomination p f x (P x)) ↔
      ∀ x, ∀ K > P x, ∀ᶠ y in 𝓝 x, dist (f x) (f y) ≤ K * g.d (p x) (p y) := by
  refine ⟨fun h x => (h x).tilt.comp (tendsto_const_nhds.prodMk_nhds tendsto_id),
    fun h x => ?_⟩
  obtain ⟨c,hc,rfl⟩ := Tile.exists_center x
  obtain ⟨d,hd,hz,hs⟩ := c.exists_post hp he hc
  rw [tension_pitch hp he c hc, ← hd, speed_stretch g d hz]
  intro C hC
  obtain ⟨r,hr,h'⟩ := Metric.mem_nhds_iff.mp (inter_mem (d.open_source.mem_nhds hz)
    (((hP.continuousAt.comp (c.continuousAt hc)).mul
      ((g.smooth d).continuousOn.continuousAt (d.open_source.mem_nhds hz)))
      (gt_mem_nhds hC)))
  have hn := Metric.ball_mem_nhds (0 : ℂ) hr
  filter_upwards [continuous_fst.continuousAt hn, continuous_snd.continuousAt hn] with pair ha hb
  refine dist_le_of_pointed (convex_ball 0 r) (fun z hz => ?_) ha hb
  obtain ⟨hw,hw'⟩ := h' hz
  have t : Tilt (𝓝 (c z)) (fun y => dist (f (c z)) (f y))
      (fun y => g.d (p (c z)) (p y)) (P (c z)) := h _
  have u : Tilt (𝓝 z) (fun y => dist (f (c z)) (f (c y)))
      (fun y => g.d (d z) (d y)) (P (c z)) := by
    rw [hd]
    exact t.comp (c.continuousAt (hs hw))
  exact (u.replace
    (hold_left (fun z w => g.d (d z) (d w)) dist (g.d_upper d hw))
    (hold_left dist (fun z w => g.d (d z) (d w)) (g.d_lower d hw))
    (g.pos d hw)).mono (le_of_lt hw')

end BondDomination

section lipschitz

variable [PreconnectedSpace S]
variable {X : Type*} [PseudoMetricSpace X] {g : ConformalMetric S} {f : S → X} {K : ℝ}

theorem dist_le (h : ∀ x, g.LipAt f x K) (x y : S) :
    dist (f x) (f y) ≤ K * g.d x y := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi K) tendsto_id).mul_const (g.d x y)) ?_
  filter_upwards [self_mem_nhdsWithin] with C (hC : K < C)
  have cp := (h x).nonneg.trans_lt hC
  let F (p : X) := C⁻¹ * dist p (f y)
  have he := g.le_ed (f := F ∘ f) (by
    intro z
    rw [← tension_id]
    have hc := (tension_id.mpr ((h z).mono hC.le)).post (F := F) (inv_nonneg.mpr cp.le)
      (by
        intro a b
        rw [Real.dist_eq]
        dsimp [F]
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr cp)]
        exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) (by positivity))
    rwa [inv_mul_cancel₀ cp.ne'] at hc) x y
  rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal (g.ed_ne_top x y)] at he
  simp only [F, Function.comp_apply, dist_self, mul_zero, dist_zero_right,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr cp.le) dist_nonneg),
    inv_mul_le_iff₀ cp] at he
  exact he

theorem lipschitz_iff :
    (∀ x, g.LipAt f x K) ↔ ∀ x y, dist (f x) (f y) ≤ K * g.d x y :=
  ⟨dist_le, fun h _ => tension_id.mp (Tilt.of_le
    (Eventually.of_forall fun _ => h ..) (fun _ => g.d_nonneg ..))⟩

end lipschitz

end ConformalMetric

section Metric

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
  {X : Type*} [PseudoMetricSpace X]

namespace ConformalMetric

/-- Local agreement with intrinsic distance. -/
def InducesLocalDistance (g : ConformalMetric S) : Prop :=
  ∀ x, ∀ᶠ p in 𝓝 (x,x), dist p.1 p.2 = g.d p.1 p.2

omit [ChartedSpace ℂ S] in
theorem pitch_tension {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    {g : ConformalMetric T} {p : S → T} {f : S → X} {x} {K}
    (h : ∀ᶠ a in 𝓝 (x,x), dist a.1 a.2 = g.d (p a.1) (p a.2)) :
    Pitch f x K ↔ g.BondDomination p f x K :=
  ⟨fun t => t.congr .rfl h, fun t => t.tilt.congr .rfl (h.mono fun _ => Eq.symm)⟩

variable [IsSurface S] {g : ConformalMetric S}

theorem InducesLocalDistance.pitch_iff (h : g.InducesLocalDistance) {f : S → X} {x} {K} :
    Pitch f x K ↔ g.LipAt f x K :=
  (pitch_tension (p := id) (h x)).trans tension_id

theorem InducesLocalDistance.pitch (h : g.InducesLocalDistance) (c : Tile S) {z} (hz : z ∈ c.source) :
    Pitch c z (g.stretch c z) := by
  have e : Pitch (@id S) (c z) 1 := Tilt.refl fun _ => dist_nonneg
  simpa using (h.pitch_iff.mp e).pitch_tile c hz

theorem InducesLocalDistance.pitch_symm (h : g.InducesLocalDistance) (c : Tile S) {x} (hx : x ∈ c.target) :
    Pitch c.symm x (g.stretch c (c.symm x))⁻¹ := by
  rw [h.pitch_iff]
  have e : Pitch (@id ℂ) (c.symm x) 1 := Tilt.refl fun _ => dist_nonneg
  have hz := c.map_target hx
  have hl : g.LipAt c.symm (c (c.symm x)) (g.stretch c (c.symm x))⁻¹ := by
    rw [lipAt_iff g c hz, inv_mul_cancel₀ (g.pos c hz).ne']
    exact e.of_eq (EventuallyEq.symm (c.eventually_left_inverse hz))
  rwa [c.right_inv hx] at hl

end ConformalMetric
end Metric

theorem ConformalMetric.wears_bounded {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    (g : ConformalMetric S) : letI := g.boundedMetricSpace; g.InducesLocalDistance :=
  g.eventually_boundedMetricSpace

theorem ConformalMetric.wears {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [PreconnectedSpace S] (g : ConformalMetric S) : letI := g.metricSpace; g.InducesLocalDistance :=
  fun _ => Eventually.of_forall fun _ => rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
