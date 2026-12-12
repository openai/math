module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.Cusp.CuspMetric
public import OAI.NumberTheory.Transcendence.IteratedPeriods.NilpotentOrbitLimits
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorAlgebra
import OAI.NumberTheory.Transcendence.IteratedPeriods.CanonicalExtension.GaugeDescent
import all OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimitProof
import all OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLengthEstimates

/-!
# Reflection at the center

Bridges to the previous flag-limit and dilation APIs.
In particular, recover convergence on the vertical-limit nilpotent
orbit in a special frame preserving the pairing.
Credits: adapts and uses OAI.NumberTheory.Transcendence.MumfordTate.Spec FlagLimit, SplitMW and scaling tools,
IteratedPeriods (coord.sum), and the period map limit estimates
(`OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.PolarizedNilpotentOrbit.exists_homogeneous_model` start; antipodal limit; ConvergesByGauges).
Import all (private) for projector convergence via ConvergesByGauges;
package in crawl_projectors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Foam

open OAI.LinearAlgebra OAI.NumberTheory.Transcendence.IteratedPeriods
open Matrix Filter OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
open NormedSpace (exp)
open scoped Matrix.Norms.Operator Topology

variable {n : Type} [Fintype n] [DecidableEq n]

section ConvergesByGauges

variable {B : Pairing n} {G : Filtration n}

lemma crawl_positive {α : Type} {l : Filter α} {f : α → Filtration n}
    (h : ConvergesByGauges l f G) (hg : B.Positive G) : ∀ᶠ a in l, B.Positive (f a) := by
  obtain ⟨g,t,e⟩ := h
  filter_upwards [t.eventually hg.near, e] with a p e
  exact e.symm ▸ p

lemma crawl_projectors {α : Type} {l : Filter α} {f : α → Filtration n}
    (h : ConvergesByGauges l f G) (hg : B.Positive G) (p) :
    Tendsto (fun a => B.P (f a) p) l (𝓝 (B.P G p)) :=
  h.tendsto_projector hg p

lemma flagLimit {f : ℝ → Filtration n}
    (h : ConvergesByGauges atTop f G) (hg : B.Positive G) : FlagLimit B f G :=
  ⟨crawl_positive h hg, hg, h.tendsto_projector hg⟩

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

lemma crawl_of_flagLimit {f : ℝ → Filtration n} (h : FlagLimit B f G) :
    ConvergesByGauges atTop f G := by
  have p := h.positive
  classical
  let g t := if a : B.Positive (f t) then a.flag else p.flag
  have lim : Tendsto g atTop (𝓝 p.flag) := by
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    intro i
    -- as in FlagLimit.of_proj
    let L : Mat n ≃ₗ[ℂ] Op (n → ℂ) :=
      Matrix.toLin'.trans LinearMap.toContinuousLinearMap
    have e {f} (hf : B.Positive f) : L (B.P f i) = hf.flag.P i :=
      ContinuousLinearMap.ext (hf.P_mulVec i)
    rw [← e p]
    apply ((L.continuous_of_finiteDimensional.tendsto _).comp (h.proj i)).congr'
    filter_upwards [h.pos] with t ht
    refine (e ht).trans ?_
    simp [g, ht]
  have chart (U) (hu : U ∈ 𝓝 (1 : Mat n)) :
      ∀ᶠ t in atTop, p.ChartAt (f t) U := by
    filter_upwards [h.pos, lim.eventually (p.flag_near (p.chartAt hu))] with t ht hg
    obtain ⟨s,hs,es⟩ := hg
    have es' : push s G = f t := es.trans (by dsimp [g]; rw [dite_eq_left ht]; rfl)
    rw [← es']; exact hs
  refine ⟨fun t => p.lift (f t), fun U hu => (chart _ hu).mono fun _ c => c.mem,
    (chart _ univ_mem).mono fun _ c => c.push.symm⟩

end ConvergesByGauges

lemma zoomRay {B : Pairing n} {N : Mat n} {F : Filtration n}
    {c : ℝ} (h : SingleOrbit B 0 N F c) (hc : RayControl) :
    ∃ (J : SplitMW N) (F' : Filtration n),
      (∀ t : ℝ, 0 < t →
        B.Isom (J.dilation (1/2) t) ∧ entrywiseConj (J.dilation (1/2) t) = J.dilation (1/2) t) ∧
      Antipodal B 0 F' ∧
      ConvergesByGauges atTop (fun t : ℝ =>
        push (J.dilation (1/2) t) (push (exp (((t : ℂ) * Complex.I) • N)) F)) F' := by
  -- as in OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.PolarizedNilpotentOrbit.exists_homogeneous_model
  obtain ⟨Z,y⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.PolarizedNilpotentOrbit.exists_real_dilation h hc
  obtain ⟨f,o,e⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.PolarizedNilpotentOrbit.orbit h
  have real {t : ℝ} (ht : 0 < t) : entrywiseConj (Z.scaleMat t) = Z.scaleMat t := by
    rw [Orbit.Zoom.scaleMat, Z.J.dilation_eq ht, entrywiseConj_exp, entrywiseConj_smul,
      y, Complex.star_def, Complex.conj_ofReal]
  have hu : ∀ i : Unit, 0 < (1 : Unit → ℝ) i := fun _ => zero_lt_one
  obtain ⟨D,l⟩ := Z.flag o hu hc
  exact ⟨Z.J.rebase (by simp), D,
    fun _ ht => ⟨Z.iso ht, real ht⟩,
    Antipodal.of_projector_limit l.positive l.proj (by
      filter_upwards [eventually_gt_atTop 0, OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.PolarizedNilpotentOrbit.antipodal_ray h o e] with t ht ha
      rw [Orbit.Zoom.point, Fr.fil_act]
      exact ha.push_real (Z.iso ht) (real ht)),
    (crawl_of_flagLimit l).congr (.of_forall fun t => by
      dsimp only
      rw [Orbit.Zoom.point, Fr.fil_act, Orbit.ray, Fr.fil_atY, e, SingleOrbit.shift_eq,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      rfl)⟩

lemma shoreRay [Tide] (vert : PeriodDiskLimitTheory)
    {B : Pairing n} {T : Mat n} {M : Groups.MHS n}
    {r : ℝ} {f : ℂ → Filtration n}
    (v : IsPolarizedPeriodDisk B 0 T r f) (h : Limit 0 T f M) :
    ∃ c : ℝ, SingleOrbit B 0 (OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.logarithm T) M.F c := by
  -- Like VerticalProof (line, via UniformPeriodBound; allows any shift):
  -- apply SingleOrbit.of. Here passing through PeriodDiskLimitTheory
  -- and working with the indicated Limit, as in Cantabile (ray).
  obtain ⟨l⟩ := vert v
  have := OAI.NumberTheory.Transcendence.IteratedPeriods.Canonical.high_neBot
  have ef : M.F = l.F f := (h.extend.convergesByGauges one_pos).unique (l.convergesByGauges v)
  have low := Tide.low v h
  refine ⟨r+l.C, SingleOrbit.of low.nil l.skew low.rat low.lowers (fun y hy => ?_)⟩
  rw [ef]
  exact l.pure v _ (by simpa using hy)

section ConvergesByGauges
variable {α : Type} {l : Filter α}
  {F : Filtration n} {f : α → Filtration n}

lemma crawl_left (h : ConvergesByGauges l f F) {g : α → Mat n} (tg : Tendsto g l (𝓝 1)) :
    ConvergesByGauges l (fun a => push (g a) (f a)) F := by
  obtain ⟨w,tw,ew⟩ := h
  exact ⟨fun a => g a * w a, by simpa using tg.mul tw,
    ew.mono fun a e => by dsimp only; rw [push_mul, e]⟩

lemma crawl_move (h : ConvergesByGauges l f F) {g : α → Mat n} {A : Mat n}
    (tg : Tendsto g l (𝓝 A)) (ha : IsUnit A) :
    ConvergesByGauges l (fun a => push (g a) (f a)) (push A F) :=
  (crawl_left (h.map ha)
    (show Tendsto (fun a => g a * A⁻¹) l (𝓝 1) by
      simpa [mat_mul_inv ha] using tg.mul_const A⁻¹)).congr
    (.of_forall fun a => by dsimp only; rw [← push_mul, mul_assoc, mat_inv_mul ha, mul_one])

end ConvergesByGauges

/-! ## Two splittings -/

open ODE

section Basis
variable {N : Mat n}

def white (J : SplitMW N) (t : ℝ) := J.dilation (1/2) t

lemma white_unit (J : SplitMW N) {t : ℝ} (ht : 0 < t) : IsUnit (white J t) :=
  J.dilation_unit ht _

lemma tideChange (J K : SplitMW N) :
    ∃ R, Tendsto (fun t => white J t * (white K t)⁻¹) atTop (𝓝 R) := by
  -- as in Single.normalized
  obtain ⟨y,hy⟩ := scale.change (p := 1/2) (by norm_num) J.w K.w 0 (J.P⁻¹ * K.P)
    (fun i j hij => J.compat.mp (K.col j) i (by omega))
  rw [Int.cast_zero, mul_zero, Growth.at_zero] at hy
  exact ⟨_, ((hy.const_mul J.P).mul_const K.P⁻¹).congr' (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    dsimp [white]
    rw [K.inv_dilation ht]
    simp only [SplitMW.dilation, mul_assoc])⟩

lemma tideInvert (J K : SplitMW N) :
    ∃ R, IsUnit R ∧ Tendsto (fun t => white J t * (white K t)⁻¹) atTop (𝓝 R) := by
  obtain ⟨R,h⟩ := tideChange J K
  obtain ⟨S,g⟩ := tideChange K J
  have e : R * S = 1 := tendsto_nhds_unique_of_eventuallyEq (h.mul g) tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun t ht => by
      simp [mul_assoc, cancel (white_unit J ht), cancel (white_unit K ht)])
  exact ⟨_, isUnit_iff_exists_inv.mpr ⟨_,e⟩, h⟩
end Basis

/-! ## The displayed basis -/

section Basis
variable {N : Mat n} {m : n → ℤ}

structure SpreadDescent (N : Mat n) (m : n → ℤ) : Prop where
  nil : IsNilpotent N
  coord : ∀ a v, v ∈ mw N a ↔ ∀ i, a < m i → v i = 0

lemma SpreadDescent.sum (H : SpreadDescent N m) : ∑ i, m i = 0 :=
  OAI.NumberTheory.Transcendence.IteratedPeriods.IsWeightCoordinateSystem.sum H.coord H.nil

def SpreadDescent.split (H : SpreadDescent N m) : SplitMW N where
  P := 1
  unit := isUnit_one
  w := m
  sum := H.sum
  compat {a x} := by
    rw [inv_one, one_mulVec]
    exact H.coord ..

lemma SpreadDescent.white_eq (H : SpreadDescent N m) :
    white H.split = brine m := by
  funext t
  simp only [white, SplitMW.dilation, SpreadDescent.split,
    inv_one, one_mul, mul_one]
  rfl

lemma brine_unit (m : n → ℤ) {t : ℝ} (ht : 0 < t) :
    IsUnit (brine m t) :=
  scale.unit _ ht _

lemma SpreadDescent.face (H : SpreadDescent N m) {M : Groups.MHS n}
    (e : M.W = mw N) {G : Filtration n} (hc : H.split.AssociatedGradedFlag M.F G) :
    sand m M = G := by
  have mu (a : ℤ) :
      diagonal (fun i => if m i = a then (1 : ℂ) else 0) = H.split.weightProjector a := by
    simp only [SplitMW.weightProjector, SpreadDescent.split, inv_one, one_mul, mul_one]
    rfl
  ext p v
  rw [mem_sand, e]
  simp_rw [mu]

  refine ⟨fun h => ?_, fun h a => hc.back a _ _ h⟩
  rw [← H.split.sum_weightProjector_mulVec v]
  apply Submodule.sum_mem
  intro a _
  simpa only [H.split.weightProjector_weightSpace (H.split.weightProjector_mem a v), ite_true] using hc.forward _ _ _ (h a)

lemma SpreadDescent.identify (H : SpreadDescent N m) {M : Groups.MHS n}
    (e : M.W = mw N) {G : Filtration n}
    (h : ConvergesByGauges atTop (fun t => push (brine m t) M.F) G)
    {B : Pairing n} {g : Mat n} (hg : IsUnit g) (hp : B.Positive (push g G)) :
    sand m M = G :=
  H.face e (H.split.associatedGradedFlag hg (flagLimit (h.map hg) hp)
    (.of_forall fun t => by rw [← H.white_eq]; rfl))

end Basis

section

lemma skirt {m : n → ℤ} {N : Mat n}
    (h : ∀ i j, -2 < m i - m j → N i j = 0) :
    Growth (-1) (fun t => brine m t * N * (brine m t)⁻¹) (rim m N) := by
  -- scale.change with its limit explicit
  rw [show (-1 : ℝ) = (1/2) * ((-2 : ℤ) : ℝ) by norm_num]
  refine .mat fun i j => (scale.term (by norm_num) _ _ _ (h i j)).congr ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [show brine m = scale m (1/2) by rfl, ← scale.neg m ht, scale.entry _ ht]
  push_cast; ring_nf

lemma ruffle {m : n → ℤ} {N : Mat n}
    (h : ∀ i j, -2 < m i - m j → N i j = 0)
    {α : Type} {l : Filter α} {t : α → ℝ} {z : α → ℂ}
    (ht : Tendsto t l atTop)
    (hz : Tendsto (fun a => z a / t a) l (𝓝 Complex.I)) :
    Tendsto (fun a => brine m (t a) * exp (z a • N) * (brine m (t a))⁻¹)
      l (𝓝 (exp (Complex.I • rim m N))) := by
  have smooth : Continuous (exp : Mat n → Mat n) := by fun_prop
  have d := (smooth.tendsto _).comp (hz.smul ((skirt h).tendsto.comp ht))
  refine d.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with a ha
  have tc : (t a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  dsimp only [Function.comp_apply]
  rw [← Matrix.exp_conj _ _ (brine_unit _ ha),
    neg_neg, mon.one, smul_smul, div_mul_cancel₀ _ tc, mul_smul_comm, smul_mul_assoc]

end

/-- Read off any finite limit of a matrix under Hermitian rescaling.
Thus weight-polarity as well. Cf. also prior
`PeriodBounds.MarkedSystems.Polarizations.Cantabile`: mw_dual pairing-vanishing
(with monodromy; here we just use the limit). -/
lemma hermitian_limit {m : n → ℤ} {Q Q₀ : Mat n}
    (h : Tendsto
      (fun t => ((brine m t)⁻¹)ᴴ * Q * (brine m t)⁻¹) atTop (𝓝 Q₀)) :
    Q₀ = salinity m Q ∧ (∀ i j, m i + m j < 0 → Q i j = 0) := by
  have velocity (i j : n) :
      Tendsto (fun t => mon (1/2 * ((-(m i + m j) : ℤ) : ℝ)) t * Q i j) atTop (𝓝 (Q₀ i j)) := by
    apply ((continuous_apply_apply i j).continuousAt.tendsto.comp h).congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    change (((brine m t)⁻¹)ᴴ * Q * (brine m t)⁻¹) i j = _
    rw [show brine m = scale m (1/2) by rfl, ← scale.neg m ht,
      scale.adj, scale.entry _ ht]
    push_cast; ring_nf
  have vanish (i j) (e : m i + m j < 0) : Q i j = 0 := by
    have w : 0 < 1/2 * ((-(m i + m j) : ℤ) : ℝ) := mul_pos (by norm_num)
      (by exact_mod_cast neg_pos.mpr e)
    exact ((Growth.at_zero.mpr (velocity i j)).weaken w).unique (Growth.mono _ _) |>.symm
  refine ⟨?_,vanish⟩
  ext i j

  apply (Growth.at_zero.mpr (velocity i j)).unique
  simpa only [Int.cast_zero, mul_zero, neg_eq_zero, salinity, Matrix.of_apply] using scale.term (p := 1/2) (by norm_num)
    (-(m i + m j)) 0 (Q i j) (fun hj => vanish _ _ (by omega))

section
variable {N : Mat n} {B : Pairing n} {m : n → ℤ} {M : Groups.MHS n}

/-- Charts back to the fixed pairing. -/
structure Water (B : Pairing n) (m : n → ℤ) (r : ℝ → Mat n)
    (R : Mat n) : Prop where
  path : Tendsto r atTop (𝓝 R)
  unit : IsUnit R
  frozen : entrywiseConj R = R
  bridge (t : ℝ) : 0 < t → B.Isom (r t * brine m t)

/-- A filtration limit supported on weight grades. -/
structure Windward (N : Mat n) (B : Pairing n) (m : n → ℤ)
    (M : Groups.MHS n) (R : Mat n) : Prop where
  cuts : ∀ i j, -2 < m i - m j → N i j = 0
  beach :
    ConvergesByGauges atTop (fun t : ℝ => push (brine m t) M.F) (sand m M)
  polar : Antipodal B 0 (push R (pearl m N M))

open OAI.NumberTheory.Transcendence.MumfordTate.Spec.ODE

lemma centerWater (H : SpreadDescent N m) {c : ℝ} (h : SingleOrbit B 0 N M.F c)
    (hc : RayControl) (cuts : ∀ i j, -2 < m i - m j → N i j = 0)
    (w : M.W = mw N) :
    ∃ r R, Water B m r R ∧ Windward N B m M R := by
  obtain ⟨J,F,jwhite,p,lim⟩ := zoomRay h hc
  obtain ⟨R,u,t⟩ := tideInvert J H.split
  simp_rw [H.white_eq] at t
  let r y := white J y * (brine m y)⁻¹
  have er {y} (hy : 0 < y) : r y * brine m y = white J y := by
    simp [r, mul_assoc, mat_inv_mul (brine_unit _ hy)]

  refine ⟨r,R,⟨t,u,?_,fun y hy => by rw [er hy]; exact (jwhite y hy).1⟩,?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq ((continuous_entrywiseConj.tendsto _).comp t) t ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have d : entrywiseConj (brine m y) = brine m y := by
      simp [brine, entrywiseConj]
    have d' : entrywiseConj (brine m y)⁻¹ = (brine m y)⁻¹ := by
      apply (brine_unit m hy).mul_right_cancel
      nth_rw 2 [← d]
      rw [← map_mul, mat_inv_mul (brine_unit m hy), map_one]
    dsimp only [Function.comp_apply, white]
    rw [map_mul, (jwhite y hy).2, d']
  let A := R * exp (Complex.I • rim m N)
  have ua : IsUnit A := u.mul (NormedSpace.isUnit_exp _)
  let v y := white J y * exp ((((y : ℝ) : ℂ) * Complex.I) • N) * (brine m y)⁻¹
  have tv : Tendsto v atTop (𝓝 A) := by
    have z : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I / y) atTop (𝓝 Complex.I) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop 0] with y hy
        exact (mul_div_cancel_left₀ _ (by exact_mod_cast hy.ne' : (y : ℂ) ≠ 0)).symm)
    refine (t.mul (ruffle cuts tendsto_id z)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp [v, mul_assoc, cancel (brine_unit m hy)]

  have cg : ConvergesByGauges atTop (fun y => push (brine m y) M.F) (push A⁻¹ F) := by
    refine (crawl_move lim (lim_inv tv ua) (mat_inv_unit ua)).congr ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have ve : v y * brine m y = white J y * exp (((y : ℂ) * Complex.I) • N) := by
      simp [v, mul_assoc, mat_inv_mul (brine_unit m hy)]
    have uv : IsUnit (v y) := ((white_unit J hy).mul (NormedSpace.isUnit_exp _)).mul
      (mat_inv_unit (brine_unit m hy))
    rw [← white, ← push_mul (white J y), ← push_mul, ← ve,
      ← mul_assoc, mat_inv_mul uv, one_mul]
  have ef : push A (push A⁻¹ F) = F := by rw [← push_mul, mat_mul_inv ua, push_one]
  have id := H.identify w cg ua (ef.symm ▸ p.1)
  refine ⟨cuts, id ▸ cg, ?_⟩
  rw [pearl, id, ← push_mul, ef]
  exact p

lemma mhsRime [Tide]
    {T : Mat n} {r : ℝ} {f : ℂ → Filtration n} (v : IsPolarizedPeriodDisk B 0 T r f)
    (h : Limit 0 T f M)
    (hm : ∀ a v, v ∈ M.W a ↔ ∀ i, a < m i → v i = 0) :
    M.W = mw (OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.logarithm T) ∧ SpreadDescent (OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.logarithm T) m ∧
      ∀ i j, -2 < m i - m j → OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.logarithm T i j = 0 := by
  have w : M.W = mw (OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.logarithm T) := funext fun k => by simpa using h.weight k
  have low := Tide.low v h
  refine ⟨w, ⟨low.nil, w ▸ hm⟩, fun i j je => ?_⟩
  have hj : Pi.single j 1 ∈ M.W (m j) := by
    rw [hm]
    intro i e
    exact Pi.single_eq_of_ne (by rintro rfl; omega) _
  have := (hm _ ((OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.logarithm T) *ᵥ Pi.single j 1)).mp (low.weight _ ⟨_,hj,rfl⟩) i (by omega)
  simpa using this

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Foam
