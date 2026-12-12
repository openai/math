module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.HeightRigidity
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.MeasurementLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Relative
import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Geodesic
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Comparison

/-!
# Height ribbons

Two chains. At each t a height h satisfies

  min(A[h(t)], B[h(t)-t]) ≤ x ≤ max(A[h(t)], B[h(t)-t]).

This simple condition suffices for all lattice expressions in
the two chains, also for geodesics by the existing call geometry.

To identify volumes, work with cooling ranks:
take t the descending quantile of the relative A/B
distribution at any interior rank.
We'll see the quantile of the relative A/x distribution
is then exactly h(t). This comes down to an order property
of tails (right call derivatives), from gap submodularity.

Rigidity: see also the predecessors referenced at that proof.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
open MeasureTheory Filter Set Topology
open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice CAT
open scoped unitInterval
universe u v

section
variable {X : Type*} [Lattice X] [Book X] [Light X] {a b x y : X} {h : ℝ → ℝ}

private lemma tail_compare (a : X) {s : ℝ}
    (e : ∀ᶠ t in 𝓝[>] s, call a y t - call a y s ≤ call a x t - call a x s) :
    (relative a x).real (Ioi s) ≤ (relative a y).real (Ioi s) := by
  have d z := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (call_hasDerivWithinAt a z s)
  refine neg_le_neg_iff.mp (le_of_tendsto_of_tendsto (d y) (d x) ?_)
  filter_upwards [e, self_mem_nhdsWithin] with t ht (st : s < t)
  rw [slope_def_field, slope_def_field]
  exact div_le_div_of_nonneg_right ht (sub_nonneg.mpr st.le)

private lemma survival_mono (a : X) (e : x ≤ y) (s : ℝ) :
    (relative a x).real (Ioi s) ≤ (relative a y).real (Ioi s) := by
  apply tail_compare
  filter_upwards [self_mem_nhdsWithin] with t (st : s < t)
  have g := gap_sup_add_gap_inf y x (shift a s) (shift a t)
  have u := shift_mono_right a st.le
  rw [sup_eq_left.mpr e, inf_eq_right.mpr e, sup_eq_right.mpr u, inf_eq_left.mpr u] at g
  unfold call
  linarith only [g]

private lemma survival_top (e : x ≤ a ⊔ y) :
    (relative a x).real (Ioi 0) ≤ (relative a y).real (Ioi 0) := by
  refine (survival_mono a e _).trans (tail_compare _ ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [call_sup a y ht.le, call_sup a y le_rfl]

private lemma survival_bot (e : a ⊓ y ≤ x) {s : ℝ} (hs : s < 0) :
    (relative a y).real (Ioi s) ≤ (relative a x).real (Ioi s) := by
  refine (tail_compare a ?_).trans (survival_mono a e s)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with t ht
  have g r (hr : r ≤ 0) : call (a ⊓ y) a (-r) = call y a (-r) := by
    rw [inf_comm, call_inf y a (neg_nonneg.mpr hr)]
  have k r (hr : r ≤ 0) : call a (a ⊓ y) r = call a y r + vol (a ⊓ y) - vol y := by
    linarith only [call_reflect a (a ⊓ y) r, call_reflect a y r, g r hr]
  rw [k _ ht.le, k _ hs.le]
  linarith only

private lemma descending_shift (a b : X) (u v : ℝ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    descending (relative (shift a u) (shift b v)) p =
    descending (relative a b) p + (v - u) := by
  refine eq_of_forall_lt_iff fun s => ?_
  rw [← sub_lt_iff_lt_add, lt_descending_iff _ _ hp, lt_descending_iff _ _ hp]
  rw [relative_shift, map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    preimage_add_const_Ioi]

private lemma pin (e₁ : a ⊓ b ≤ x) (e₂ : x ≤ a ⊔ b) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (he : descending (relative a b) p = 0) :
    descending (relative a x) p = 0 := by
  apply le_antisymm
  · by_contra! e
    have h := (lt_descending_iff _ _ hp).mp e
    exact he.le.not_gt ((lt_descending_iff _ _ hp).mpr (h.trans_le (survival_top e₂)))
  · by_contra! e
    have h := (lt_descending_iff (relative a b) _ hp).mp (e.trans_eq he.symm)
    exact lt_irrefl _ ((lt_descending_iff _ _ hp).mpr (h.trans_le (survival_bot e₁ e)))

private lemma descending_height (hx : Height a b x h) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    descending (relative a x) p = h (descending (relative a b) p) := by
  obtain ⟨l,u⟩ := hx.ribbon (descending (relative a b) p)
  have e := pin l u hp (by rw [descending_shift _ _ _ _ hp]; ring)
  rw [← shift_zero x, descending_shift _ _ _ _ hp] at e
  linarith only [e]

private lemma Height.map (hx : Height a b x h) :
    MeasurePreserving h (relative a b) (relative a x) where
  measurable := hx.continuous.measurable
  map_eq := by
    rw [← (map_descending (relative a b)).map_eq,
      Measure.map_map hx.continuous.measurable (measurable_descending _)]
    refine (Measure.map_congr ?_).trans (map_descending _).map_eq
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hp => (descending_height hx hp).symm

end

variable {X : Type*} [Lattice X] [Book X]
variable {a b x y : X} {f g : ℝ → ℝ}

private lemma Height.left (a b : X) (s : ℝ) : Height a b (shift a s) (fun _ => s) :=
  ⟨continuous_const, fun _ => ⟨inf_le_left, le_sup_left⟩⟩

private lemma Height.right (a b : X) (s : ℝ) : Height a b (shift b s) (fun t => t+s) := by
  refine ⟨by fun_prop, fun t => ?_⟩
  rw [add_sub_cancel_left]
  exact ⟨inf_le_right, le_sup_right⟩

private lemma Height.translate (hx : Height a b x f) (s : ℝ) :
    Height a b (shift x s) (fun z => f z + s) := by
  refine ⟨hx.continuous.add continuous_const, fun t => ?_⟩
  rw [show f t + s - t = f t - t + s by ring, ← shift_shift, ← shift_shift, ← shift_inf,
    ← shift_sup, shift_le_shift_iff, shift_le_shift_iff]
  exact hx.ribbon t

private lemma Height.join (hx : Height a b x f) (hy : Height a b y g) :
    Height a b (x ⊔ y) (fun t => max (f t) (g t)) := by
  refine ⟨hx.continuous.max hy.continuous, fun t => ⟨?_,?_⟩⟩
  · rcases max_choice (f t) (g t) with e|e
    · rw [e]; exact (hx.ribbon t).1.trans le_sup_left
    · rw [e]; exact (hy.ribbon t).1.trans le_sup_right
  · have m : Monotone fun s => shift a s ⊔ shift b (s-t) := by
      intro s t e
      exact sup_le_sup (shift_mono_right _ e) (shift_mono_right _ (by gcongr))
    exact sup_le ((hx.ribbon t).2.trans (m (le_max_left ..)))
      ((hy.ribbon t).2.trans (m (le_max_right ..)))

private lemma Height.meet (hx : Height a b x f) (hy : Height a b y g) :
    Height a b (x ⊓ y) (fun t => min (f t) (g t)) := by
  refine ⟨hx.continuous.min hy.continuous, fun t => ⟨?_,?_⟩⟩
  · have m : Monotone fun s => shift a s ⊓ shift b (s-t) := by
      intro s t e
      exact inf_le_inf (shift_mono_right _ e) (shift_mono_right _ (by gcongr))
    exact le_inf ((m (min_le_left ..)).trans (hx.ribbon t).1)
      ((m (min_le_right ..)).trans (hy.ribbon t).1)
  · rcases min_choice (f t) (g t) with e|e
    · rw [e]; exact inf_le_left.trans (hx.ribbon t).2
    · rw [e]; exact inf_le_right.trans (hy.ribbon t).2

section
variable [MetricSpace X] [Priced X]

private lemma Height.lp (hx : Height a b x f) : MemLp f 2 (relative a b) :=
  (memLp_relative a x).comp_measurePreserving hx.map

private lemma Height.av (hx : Height a b x f) :
    vol x - vol a = ∫ t, f t ∂(relative a b) := by
  rw [← relative_mean, ← hx.map.map_eq, integral_map hx.map.measurable.aemeasurable (by fun_prop)]

private lemma Height.volume (hx : Height a b x f) (hy : Height a b y g) :
    vol y - vol x = ∫ t, g t - f t ∂(relative a b) := by
  rw [integral_sub (hy.lp.integrable (by norm_num)) (hx.lp.integrable (by norm_num)),
    ← hy.av, ← hx.av, sub_sub_sub_cancel_right]

private lemma Height.law (hx : Height a b x f) (hy : Height a b y g) :
    relative x y = (relative a b).map (g - f) := by
  have m := (hy.continuous.sub hx.continuous).measurable.aemeasurable (μ := relative a b)
  have := (Measure.isProbabilityMeasure_map_iff m).mpr inferInstance
  refine (callReader.unique x y _ ?_).symm
  funext s
  rw [curve_map m, callReader.formula, hx.volume (hx.join (hy.translate _))]
  congr 1
  funext t
  rw [← max_sub_sub_right, sub_self, Pi.sub_apply, sub_right_comm, sub_eq_add_neg (g t), max_comm]
  rfl

private lemma Height.order (hx : Height a b x f) (hy : Height a b y g) :
    x ≤ y ↔ f ≤ᵐ[relative a b] g := by
  rw [← shift_zero y, ← relative_ge_iff, hx.law hy,
    ae_map_iff (hy.continuous.sub hx.continuous).measurable.aemeasurable (measurableSet_Ici)]
  simp [EventuallyLE]

private theorem twoChains (a b : X) : TwoChains a b where
  left := Height.left a b
  right := Height.right a b
  translate := Height.translate
  join := Height.join
  meet := Height.meet
  read hx hy :=
    { square_integrable := hx.lp
      diff_integrable := (hy.lp.sub hx.lp).integrable (by norm_num)
      volume := hx.volume hy
      law := hx.law hy
      sq_integrable := (hy.lp.sub hx.lp).integrable_sq
      square := by
        rw [← second_relative, hx.law hy,
          integral_map (hy.continuous.sub hx.continuous).measurable.aemeasurable (by fun_prop)]
        rfl
      order := hx.order hy
      eq_iff := by
        rw [le_antisymm_iff, hx.order hy, hy.order hx]
        exact (eventuallyLE_antisymm_iff ..).symm }

end

private lemma height_chord [MetricSpace X] [Priced X] [Space X] (a b : X) (u : I) :
    Height a b (chord a b u) (fun t => u * t) := by
  refine ⟨by fun_prop, fun t => ?_⟩
  rw [← chord_opposite_shift a b t u, sub_mul, one_mul]
  exact ⟨inf_le_chord .., chord_le_sup ..⟩

private lemma height_poly (a b : X) (u : I) (s : GridSet) :
    Height a b (interpolant a b u s) (polygon u s) := by
  rcases s with ⟨s,hs⟩
  unfold interpolant polygon
  dsimp only
  induction hs using Finset.Nonempty.cons_induction with
  | singleton r =>
    simp only [Finset.sup'_singleton]
    exact (Height.left ..).meet (Height.right ..)
  | cons r s hr hs ih =>
    simp only [Finset.sup'_cons hs]
    exact ((Height.left ..).meet (Height.right ..)).join ih

private lemma polygon_error (u : I) {s : GridSet} {r : ℝ} (hr : r ∈ s.val) (t : ℝ) :
    |polygon u s t - u * t| ≤ |r - t| := by
  have u0 := u.2.1
  have u1 := unitInterval.one_minus_nonneg u
  rw [abs_sub_le_iff]
  constructor
  · suffices polygon u s t ≤ u * t by exact (sub_nonpos.mpr this).trans (abs_nonneg _)
    refine Finset.sup'_le _ _ fun x _ => ?_
    rcases le_total x t with h|h
    · exact min_le_of_left_le (by gcongr)
    · apply min_le_of_right_le
      linear_combination (1 - (u : ℝ)) * h
  · rw [sub_le_comm]
    refine le_trans ?_ (Finset.le_sup' (fun x : ℝ => min (u * x) (t + ((u:ℝ) - 1) * x)) hr)
    apply le_min
    · linear_combination (u : ℝ) * neg_le_abs (r-t) + (1 - (u : ℝ)) * abs_nonneg (r-t)
    · linear_combination (1 - (u : ℝ)) * le_abs_self (r-t) + (u : ℝ) * abs_nonneg (r-t)

/-- Filter of increasingly fine finite grids. -/
private def meshFilter : Filter GridSet :=
  ⨅ q : ℚ, ⨅ δ : {δ : ℚ // 0 < δ},
    𝓟 {s : GridSet | ∃ r ∈ s.val, |r - q| < δ.val}

local instance : meshFilter.IsCountablyGenerated := by
  unfold meshFilter
  infer_instance

private lemma meshFilter_near (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in meshFilter, ∃ r ∈ s.val, |r - t| < ε := by
  obtain ⟨q,l,u⟩ := exists_rat_btwn (show t < t+ε/2 by linarith)
  obtain ⟨δ,d,e⟩ := exists_rat_btwn (half_pos hε)
  refine mem_iInf_of_mem q (mem_iInf_of_mem ⟨δ, by exact_mod_cast d⟩ ?_)
  rintro s ⟨r,m,h⟩
  refine ⟨r,m,(abs_sub_le r (q:ℝ) t).trans_lt ?_⟩
  rw [abs_of_pos (sub_pos.mpr l)]
  linarith

private lemma tends_polygon (u : I) (t : ℝ) :
    Tendsto (fun s => polygon u s t) meshFilter (𝓝 (u * t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [meshFilter_near t hε] with s hs
  obtain ⟨r,hr,h⟩ := hs
  exact (polygon_error u hr t).trans_lt h

private lemma polygon_growth (u : I) :
    ∀ᶠ s in meshFilter, ∀ t, |polygon u s t - u * t| ≤ 1 + |t| := by
  filter_upwards [meshFilter_near 0 one_pos] with s hs t
  obtain ⟨r,m,h⟩ := hs
  refine (polygon_error u m t).trans ((abs_sub _ _).trans ?_)
  rw [sub_zero] at h
  gcongr

section
variable [MetricSpace X] [Priced X] [Space X]

private lemma mesh_tends (a b : X) (u : I) :
    Tendsto (interpolant a b u) meshFilter (𝓝 (chord a b u)) := by
  suffices Tendsto (fun s => dist (chord a b u) (interpolant a b u s)^2) meshFilter (𝓝 0) by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [dist_comm (chord a b u)]
      using this.sqrt
  have reads s := (twoChains a b).read (height_chord a b u) (height_poly a b u s)
  simp_rw [fun s => (reads s).square]
  rw [← integral_zero ℝ ℝ (μ := relative a b)]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => (1 + |t|)^2)
    (Eventually.of_forall fun s => (reads s).sq_integrable.1) ?_ ?_ ?_
  · filter_upwards [polygon_growth u] with s hs
    refine Eventually.of_forall fun t => ?_
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hs _) _
  · have h : MemLp (fun t : ℝ => |t|) 2 (relative a b) := by
      simpa only [id_eq, Real.norm_eq_abs] using (memLp_relative a b).norm
    have h' : MemLp (fun t => 1 + |t|) 2 (relative a b) := (memLp_const (1:ℝ)).add h
    exact h'.integrable_sq
  · refine Eventually.of_forall fun t => ?_
    simpa using (((tends_polygon u t).sub (tendsto_const_nhds (x := (u:ℝ) * t))).pow 2)

private theorem geodesicHeights (a b : X) : GeodesicHeights a b where
  volume := vol_chord a b
  law u v := by
    simp only [sub_mul]
    exact (height_chord a b u).law (height_chord a b v)
  height := height_chord a b
  height_poly := height_poly a b
  mesh u l h := by
    have lm : l ≤ meshFilter := le_iInf₂ fun q δ =>
      le_principal_iff.mpr (h _ _ (by exact_mod_cast δ.property))
    exact ⟨(mesh_tends a b u).mono_left lm, fun t => (tends_polygon u t).mono_left lm,
      (polygon_growth u).filter_mono lm⟩
  grid_directed := by
    have : IsDirectedOrder GridSet :=
      ⟨fun s t => ⟨⟨s.val ∪ t.val,s.property.mono Finset.subset_union_left⟩,
        Finset.subset_union_left, Finset.subset_union_right⟩⟩
    have : Nonempty GridSet := ⟨⟨{(0:ℝ)}, Finset.singleton_nonempty _⟩⟩
    exact atTop_neBot
  direct u := by
    refine (mesh_tends a b u).mono_left (le_iInf₂ fun q δ => le_principal_iff.mpr ?_)
    filter_upwards [eventually_ge_atTop (⟨{(q:ℝ)},Finset.singleton_nonempty _⟩ : GridSet)] with s hs
    refine ⟨q,hs (Finset.mem_singleton_self _),?_⟩
    rw [sub_self, abs_zero]
    exact_mod_cast δ.property
end

/-!
Rigidity. Heavily reuse the Schanuel GHZ comparison proofs.
Adapt Euclidean specialization and axes argument like
OAI.NumberTheory.Transcendence.TensorRate ClearSky Pillars Apex `form`, `rigid`; their credits.
Here even any spanning family.
Also OAI.NumberTheory.Transcendence.TensorRate Rates Antipodal (related; not needed here).
-/

section Rigidity
open GHZ.Apartment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [MetricSpace Y] [Space Y]

private noncomputable def euclideanForm : Form E where
  d x y := dist x y ^ 2
  symm _ _ := by rw [dist_comm]
  self _ := by simp
  chord _ _ _ _ := by
    simp only [blend, dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left,
      inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring

private theorem rigidity : LineRigidity E Y where
  ends f s hc a ha b hb e z hz hz' y hy h := by
    have cheap : Cheap s euclideanForm f :=
      fun _ _ hx hy => pow_le_pow_left₀ dist_nonneg (hc _ hx _ hy) 2
    obtain ⟨u,v,hu,hv,uv,rfl⟩ := hz'
    obtain rfl : u = 1 - v := by linarith
    let t : I := ⟨v,hv.le,by linarith⟩
    have ab : Exact euclideanForm f a b := congrArg (· ^ 2) e
    have yz : Exact euclideanForm f y (blend a b t) := congrArg (· ^ 2) h
    constructor <;> refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    · exact cheap.back ha hb ab hy t (by change v < 1; linarith) hz yz
    · exact cheap.back hb ha ab.symm hy (σ t)
        (by rw [unitInterval.coe_symm_eq]; change 1 - v < 1; linarith)
        ((blend_rev a b t).symm ▸ hz) ((blend_rev a b t).symm ▸ yz)
  axes f hc axes span he x y := by
    have cheap : Cheap univ euclideanForm f :=
      fun _ _ _ _ => pow_le_pow_left₀ dist_nonneg (hc ..) 2
    have claim (v) (hv : v ∈ Submodule.span ℝ axes) :
        ∀ (x : E) (t : ℝ), Exact euclideanForm f x (x + t • v) := by
      induction hv using Submodule.span_induction with
      | mem v h => exact fun x t => congrArg (· ^ 2) (he v h x t)
      | zero => simp [Exact, euclideanForm]
      | add u v _ _ hu hv =>
        intro x t
        refine cheap.back trivial trivial (hv _ (-(2*t))) trivial
          halfTime (by norm_num) trivial ?_
        convert hu x t using 1
        rw [blend, coe_halfTime]
        module
      | smul r u _ hu =>
        intro x t
        rw [← mul_smul]
        exact hu ..
    have h := claim (y-x) (by rw [span]; trivial) x 1
    rw [one_smul, add_sub_cancel] at h
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h

end Rigidity

public theorem linesClaim : LinesClaim.{u,v} where
  heights := twoChains
  chords := geodesicHeights
  rigidity _ _ _ _ _ _ := rigidity

public theorem boundedCall : BoundedCall := by
  intro μ hμ L h
  have p : -L ≤ L := by
    obtain ⟨_,hz⟩ := h.exists
    exact (abs_le.mp hz).1.trans (abs_le.mp hz).2
  have m : MemLp id 2 μ := MemLp.of_bound measurable_id.aestronglyMeasurable L
    (by simpa using h)
  have i := m.integrable (by norm_num)
  have z : EqOn (curve μ) (fun _ => 0) (Ioi L) := fun _ ht =>
    (curve_zero_iff i).mpr (h.mono fun _ hz =>
      (abs_le.mp hz).2.trans (le_of_lt ht))
  have b := (continuous_curve i).integrableOn_Icc (μ := volume) (a := -L) (b := L)
    |>.mono_set Ioc_subset_Icc_self
  refine ⟨m.integrable_sq, integrable_excess i, b, ?_⟩
  have c : IntegrableOn (curve μ) (Ioi L) :=
    integrableOn_zero.congr_fun z.symm measurableSet_Ioi
  obtain ⟨j,E⟩ := second_excess i (Ioc_union_Ioi_eq_Ioi p ▸ b.union c)
  rw [← Ioc_union_Ioi_eq_Ioi p, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi b c, setIntegral_congr_fun measurableSet_Ioi z,
    integral_zero, add_zero] at E
  rw [← E, curve, ← integral_const_mul]
  have e : L ^ 2 = ∫ _, L ^ 2 ∂μ := by simp
  rw [e, ← integral_sub' (integrable_const _) ((integrable_excess i _).const_mul _),
    ← integral_add ((integrable_const _).sub ((integrable_excess i _).const_mul _)) j]
  refine integral_congr_ae (h.mono fun x hx => ?_)
  dsimp
  rw [posPart_eq_self.mpr (sub_nonneg.mpr (abs_le.mp hx).1)]
  ring

end OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
