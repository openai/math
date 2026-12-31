module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Lode

/-!
Discount bounds by differentiating price curves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Filter KH

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {w : Dose o l} {g : Rise l Unit} {j : ℕ}
  {a : District g} {M : Type} {s : Coffer g M}
  {b y L : ℝ}

open scoped _root_.Topology

def District.price (a : District g) (x : S.clock.Pigment → ℝ) (y : ℝ) :=
  ∫ z in (0:ℝ)..y, a.rent x z

abbrev Fluid (a : District g) := Continuous (Function.uncurry a.rent)

section
omit [VelocityKit] [Serre.Available]
variable (cnt : Fluid a)
include cnt

lemma price_continuous : Continuous (Function.uncurry a.price) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z : (S.clock.Pigment → ℝ) × ℝ => a.rent z.1)
    (cnt.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd

lemma price_deriv (x y) : HasDerivAt (a.price x) (a.rent x y) y := by
  have h : Continuous (a.rent x) := cnt.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
    (h.stronglyMeasurableAtFilter ..) h.continuousAt

lemma harvest {P} (k : IsCompact P) (d b ε : ℝ) (hb : 0 < b) (hp : 0 < ε) :
    ∃ y ∈ Set.Ioo 0 b, ∀ x ∈ P,
      a.rent x b - ε < a.rent x y ∧ d*a.price x b - d*a.price x y < ε := by
  have cb : Continuous (fun x : (S.clock.Pigment → ℝ) × ℝ => (x.1,b)) := continuous_fst.prodMk continuous_const
  have pc := price_continuous cnt
  have ok : IsOpen {z : (S.clock.Pigment → ℝ) × ℝ | a.rent z.1 b - ε < a.rent z.1 z.2 ∧
      d*a.price z.1 b - d*a.price z.1 z.2 < ε} :=
    (isOpen_lt ((cnt.comp cb).sub continuous_const) cnt).inter
      (isOpen_lt ((continuous_const.mul (pc.comp cb)).sub (continuous_const.mul pc))
        continuous_const)
  obtain ⟨U,V,-,op,p,q,h⟩ := generalized_tube_lemma k
    (isCompact_singleton (x := b)) ok (by rintro ⟨x,y⟩ ⟨-,rfl⟩; simp [hp])
  obtain ⟨y,yb,m⟩ := (show ∀ᶠ y in 𝓝[<] b, y ∈ Set.Ioo 0 b ∧ y ∈ V from
    inter_mem (Ioo_mem_nhdsLT hb)
      (mem_nhdsWithin_of_mem_nhds (op.mem_nhds (q rfl)))).exists
  exact ⟨y,yb, fun x hx => h (a := (x,y)) ⟨p hx,m⟩⟩
end

abbrev Dose.hue (w : Dose o l) := w.t.sched.pigment w.A
abbrev Dose.Steady (w : Dose o l) :=
  Tendsto (fun i => (w.T i).sched.pigment w.A) w.U.f (𝓝 w.hue)

def deep {a : District g} (E : Set (Bill a)) :=
  ∀ d, ∃ e ∈ E, d < e.D

structure Mine (t : Trip w g j) (a : District g) (s : Coffer g M)
    (E : Set (Bill a)) (b L : ℝ) : Prop extends Sounding t a s L where
  steady : w.Steady
  price (e) : e ∈ E → ∀ y ∈ Set.Icc 0 (2*b),
    rk (t.delta e y) = e.D * a.price w.hue y

variable {E : Set (Bill a)} {t : Trip w g j}
  [BeaconAPI.{0}] [Wall.MatchAPI] [w.U.CI]

theorem Mine.upper (hb : 0 < b) (dp : deep E) (cnt : Fluid a)
    (h : Mine t a s E b L)
    {I : Type} [Fintype I] (z : I → Sprig g) (k : I → w.Cuts)
    (receipts : ∀ i, ∃ c, Receipt t a (z i) (k i) b c) :
    w.Low a b k := by
  choose c paid using receipts
  intro W hw ε hp
  have Wp := zero_lt_one.trans_le hw
  have cmp : rk (Finset.univ.sup fun i => t.hull (k i) W) ≤ W*a.rent w.hue b := by
    apply ge_of_tendsto ((price_deriv cnt w.hue b).tendsto_slope_zero_right.const_mul W)
    have room (i : I) : ∀ᶠ δ in 𝓝[>] (0:ℝ), b+δ < c i := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (paid i).lt)] with _ hi
      linarith [hi.2]
    filter_upwards [Ioo_mem_nhdsGT hb, eventually_all.mpr room] with δ δb ok
    simp only [smul_eq_mul, ← div_eq_inv_mul]
    have zlim : Tendsto (a.price w.hue) (𝓝[<] b) (𝓝 (a.price w.hue b)) :=
      (price_deriv cnt ..).continuousAt.continuousWithinAt
    apply ge_of_tendsto (((tendsto_const_nhds.sub zlim).div_const δ).const_mul W)
    filter_upwards [Ioo_mem_nhdsLT hb] with y yb
    obtain ⟨d,top⟩ := eventually_atTop.mp
      (h.toSounding.up yb.1.le yb.2 δb.1.le)
    obtain ⟨e,em,hi⟩ := dp (max d (W/δ))
    obtain ⟨big,long⟩ := max_lt_iff.mp hi
    have room : b+δ ∈ Set.Icc 0 (2*b) :=
      ⟨(add_pos hb δb.1).le,by linarith [δb.2]⟩
    refine (upper_clip z k c paid e (increasing h.cut) δb.1 ok Wp
      ((div_lt_iff₀' δb.1).mp long)
      (h.toSounding.forms _ room.1)).trans (mul_le_mul_of_nonneg_left ?_ Wp.le)
    rw [clip_rank,h.price e em _ room]
    have p := rk_mono (top _ big.le e rfl)
    rw [h.price e em y ⟨yb.1.le,by linarith [yb.2]⟩] at p
    rw [mul_comm δ] at p
    rw [mul_comm δ, ← mul_div_mul_left (a.price w.hue (b+δ) - a.price w.hue y) δ e.dp.ne',
      mul_sub]
    exact div_le_div_of_nonneg_right (sub_le_sub le_rfl p) (mul_pos e.dp δb.1).le
  have rent : Tendsto (fun i => w.wage a b (w.T i)) w.U.f (𝓝 (a.rent w.hue b)) :=
    (cnt.tendsto _).comp (h.steady.prodMk_nhds tendsto_const_nhds)
  have less := cmp.trans_lt (mul_lt_mul_of_pos_left
    (lt_add_of_pos_right _ hp) Wp)
  filter_upwards [Tendsto.eventually_lt
    (t.joined Finset.univ k (fun i => (paid i).quick) W)
    ((rent.add_const ε).const_mul W) less] with i hi
  exact (div_le_iff₀ (w.unit_pos i)).mp hi.le

lemma Mine.lower_speed (cnt : Fluid a) (h : Mine t a s E b L)
    {e} (he : e ∈ E)
    {q : ℝ} (hq : q ∈ Set.Ioc 0 (2*b))
    {K d r} (sp : w.Speed K r) (le : t.delta e q ≤ t.hull K d) :
    a.rent w.hue q ≤ r := by
  apply le_of_tendsto ((price_deriv cnt w.hue q).tendsto_slope.mono_left
    (nhdsLT_le_nhdsNE q))
  filter_upwards [Ioo_mem_nhdsLT hq.1] with z hz
  rw [slope_comm, slope_def_field, div_le_iff₀ (sub_pos.mpr hz.2)]
  have qp := sub_nonneg.mpr hz.2.le
  have u := hull_slope t sp le (mul_nonneg qp e.dp.le)
  rw [clip_rank,h.price e he q ⟨hq.1.le,hq.2⟩] at u
  have v := rk_mono (h.toSounding.down e hz.1.le qp)
  rw [add_sub_cancel, h.price e he z ⟨hz.1.le,hz.2.le.trans hq.2⟩] at v
  apply le_of_mul_le_mul_right _ e.dp
  linarith

/-- Receipt issued uniformly over trips. -/
theorem mine_lower (cnt : Fluid a) (cut : a.Cut s) (dp : deep E)
    (hb : 0 < b) {P} (cp : IsCompact P) {e} (he : e ∈ E) (L ε : ℝ) (hp : 0 < ε) :
    ∃ R : Finset (M × Lift),
      ∀ {w : Dose o l} {j} {t : Trip w g j} [w.U.CI],
        Mine t a s E b L → w.hue ∈ P →
        ∀ v : w.Cuts,
          (∀ m ∈ R, ∃ k c, Receipt t a (s.mint m) k b c ∧ ∀ᶠ i in w.U.f, k i ≤ v i) →
          KH.debt e.P j t.valid t.v (b • e.e) v ≤ ENNReal.ofReal ε ∧
          ∀ᶠ i in w.U.f, (w.wage a b (w.T i) - ε) * w.unit i ≤ rk (v i) := by
  obtain ⟨y,yb,har⟩ := harvest cnt cp e.D b ε hb hp
  obtain ⟨D0,p⟩ := eventually_atTop.mp (compass cut yb.1.le yb.2 le_rfl L (T := 0))
  obtain ⟨e',he',hi⟩ := dp (max D0 e.D)
  obtain ⟨rd,big⟩ := max_lt_iff.mp hi
  obtain ⟨R,d,ros⟩ := p _ rd.le
  refine ⟨R,?_⟩
  intro w j t _ h mem v receipts
  obtain ⟨K,⟨r,sp⟩,kv,pay⟩ := receipts_collect s.mint ros.depth.1 receipts
  have le := (ros.forms h.toSounding e' le_rfl yb.1.le hb _ pay).2
  have bb : b ≤ 2*b := by linarith
  obtain ⟨rent,small⟩ := har _ mem
  constructor
  · refine (debt_bound ⟨r,sp⟩ kv _ ((h.toSounding.mono big.le yb.1.le le_rfl).trans le)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [gap,inf_eq_right.mpr (h.toSounding.mono le_rfl yb.1.le yb.2.le),
      h.price e he b ⟨hb.le,bb⟩,h.price e he y ⟨yb.1.le, yb.2.le.trans bb⟩]
    exact small.le
  · have lo := rent.trans_le (h.lower_speed cnt he' ⟨yb.1, yb.2.le.trans bb⟩ sp le)
    have limit : Tendsto (fun i => w.wage a b (w.T i)) w.U.f (𝓝 (a.rent w.hue b)) :=
      (cnt.tendsto _).comp (h.steady.prodMk_nhds tendsto_const_nhds)
    filter_upwards [kv,Tendsto.eventually_lt (limit.sub_const ε) sp lo] with i le lt
    exact ((le_div_iff₀ (w.unit_pos i)).mp lt.le).trans (rk_mono le)

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
