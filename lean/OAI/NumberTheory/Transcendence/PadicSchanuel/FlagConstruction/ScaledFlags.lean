module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.WeightProfiles
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RootsOfUnityOrder
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MeasurementScales
import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.ReturnTests

/-!
# Weight rescaling of polynomial flags

A diagonal rescaling with weights depending on the grade and the disc exponent suppresses the
off-diagonal entries and yields horizontal estimates for returns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction
open OAI.NumberTheory.Transcendence.Schanuel
  OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
  OAI.NumberTheory.Transcendence.Schanuel.Growth
open Polylogarithm MatrixModels Matrix Filter Metric Topology

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p}

abbrev height (s : MeasurementStage j) (i : s.f.I) : ℝ :=
  s.clock.k i ^ 5

lemma height_grows (s : MeasurementStage j) :
    Tendsto (height s) s.f.V atTop :=
  (tendsto_pow_atTop (by decide : (5:ℕ) ≠ 0)).comp s.clock.grows

structure Gauge (s : MeasurementStage j) (sh : Shape) where
  /-- MarkedDisk exponent -/
  D : ℕ
  room : 5*D + 10*sh.R ≤ s.N

namespace Gauge

variable {s : MeasurementStage j} {sh : Shape} (g : Gauge s sh)

abbrev E := 5*g.D
abbrev wt := sh.weight g.E

lemma wt_le (w) : g.wt w ≤ s.N :=
  (sh.weight_le g.E w).trans g.room

include g in
lemma gr_le (w) : sh.grade w ≤ s.N :=
  (sh.grade_le_weight g.E w).trans (g.wt_le w)

abbrev profile (u : s.f.I → GL sh.Wire ℂ) :=
  sh.series g.E s.f.V u

open OAI.Analysis

abbrev read (u : s.f.I → GL sh.Wire ℂ) : Register s.batch s.band sh.Wire :=
  s.m.x (g.profile u)

def Fitted (u : s.f.I → GL sh.Wire ℂ) : Prop :=
  ∀ᶠ i in s.f.V, sh.GradedGLBounds (height s i) g.D (u i)

private def base (s : MeasurementStage j) (i : s.f.I) : ℂˣ :=
  Units.mk0 (s.clock.k i) (Complex.ofReal_ne_zero.mpr (s.clock.k_pos i).ne')

private def beams (i : s.f.I) : GL sh.Wire ℂ :=
  beam g.wt (base s i)

private def clad (i : s.f.I) (u : GL sh.Wire ℂ) : GL sh.Wire ℂ :=
  (g.beams i)⁻¹ * u * g.beams i

private lemma clad_formula i u v w :
    (g.clad i u).val v w =
      (s.clock.k i : ℂ)⁻¹ ^ g.wt v * u.val v w * (s.clock.k i : ℂ) ^ g.wt w := by
  unfold clad beams
  rw [← map_inv, Units.val_mul, Units.val_mul, beam_val, beam_val, mul_diagonal, diagonal_mul,
    Units.val_inv_eq_inv_val]
  rfl

private lemma same_gap {v w} (h : v.isLeft = w.isLeft) (lt : sh.grade w < sh.grade v) :
    2 + 5 * (sh.grade v - sh.grade w) + g.wt w + 1 ≤ g.wt v := by
  rcases v with _ | _ <;> rcases w with _ | _ <;> try contradiction
  · unfold wt
    rw [Shape.weight_inl, Shape.weight_inl]
    omega
  · unfold wt
    rw [Shape.weight_inr, Shape.weight_inr]
    omega

private lemma suppress {k : ℝ} (hk : 1 ≤ k) {a : Matrix sh.Wire sh.Wire ℂ}
    (ha : sh.GradedBounds (k^5) g.D a) {v w} (hne : v ≠ w) :
    ‖a v w‖ * k ^ g.wt w * k ≤ k ^ g.wt v := by
  have hk' : 0 < k := one_pos.trans_le hk
  rcases eq_or_ne (a v w) 0 with h | h
  · rw [h, norm_zero, zero_mul, zero_mul]
    positivity
  have lt := ha.raises hne h
  have step {d : ℕ} (hs : ‖a v w‖ ≤ k ^ d) (gap : d + g.wt w + 1 ≤ g.wt v) :
      ‖a v w‖ * k ^ g.wt w * k ≤ k ^ g.wt v := by
    refine le_trans ?_ (pow_le_pow_right₀ hk gap)
    rw [pow_succ, pow_add]
    gcongr
  by_cases hv : v.isLeft = w.isLeft
  · apply step _ (g.same_gap hv lt)
    refine (ha.same _ _ hv).trans ?_
    rw [pow_add, pow_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Real.sqrt_le_left (by positivity), Real.sqrt_le_left (by positivity),
      ← pow_mul, ← pow_mul]
    exact (Real.log_le_self (by positivity)).trans (pow_le_pow_right₀ hk (by decide))
  · apply step (d := g.E) ((ha.bound v w).trans_eq (pow_mul _ 5 g.D).symm)
    rcases v with _ | _ <;> rcases w with _ | _ <;> try contradiction
    · unfold wt
      rw [Shape.weight_inl, Shape.weight_inr]
      omega
    · exact (h (ha.bot ..)).elim

private lemma clad_small {i u} (hu : sh.GradedBounds (height s i) g.D u.val) (v w) :
    dist ((g.clad i u).val v w) ((1 : Matrix sh.Wire sh.Wire ℂ) v w) ≤
      (s.clock.k i)⁻¹ := by
  rw [clad_formula]
  have pos := s.clock.k_pos i
  rcases eq_or_ne v w with rfl | hne
  · rw [hu.diag v, one_apply_eq, mul_one, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr pos.ne')), dist_self]
    positivity
  rw [one_apply_ne hne, dist_zero_right, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos, inv_pow, mul_assoc,
    inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ pos]
  exact g.suppress (s.clock.one_lt_k i).le hu hne

variable {u v : s.f.I → GL sh.Wire ℂ}

open scoped Matrix.Norms.Operator

private lemma clad_tendsto (hu : g.Fitted u) :
    Tendsto (fun i => (g.clad i (u i)).val) s.f.V (𝓝 1) := by
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (s.clock.grows.inv_tendsto_atTop)
  exact hu.mono fun i hi => g.clad_small hi.val a b

local notation "gr" => (fun w => (sh.grade w : ℤ))

private lemma clad_horizontal (i) {f : ℂ → GL sh.Wire ℂ}
    (h : Interpolation.Horizontal gr (fun z => (f z).val)) :
    Interpolation.Horizontal gr (fun z => (g.clad i (f z)).val) := by
  let a := g.beams i
  let b := a⁻¹
  let F := fun z => (f z).val
  have hm : AnalyticOnNhd ℂ (fun z => b.val * F z) (closedBall 0 1) :=
    analyticOnNhd_const.mul h.hol
  refine ⟨hm.mul analyticOnNhd_const, fun z hz => ?_⟩
  change ShiftHomog gr gr 1
    ((b.val * F z * a.val)⁻¹ * deriv (fun t => b.val * F t * a.val) z)
  have e : deriv (fun t => b.val * F t) z = b.val * deriv F z :=
    deriv_const_mul _ (h.hol z hz).differentiableAt
  erw [deriv_mul_const (hm z hz).differentiableAt, e, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  rw [← Matrix.coe_units_inv a, ← Matrix.coe_units_inv b, Matrix.mul_assoc,
    Matrix.mul_assoc]
  rw [Matrix.mul_assoc b.val, ← Matrix.mul_assoc b⁻¹.val, Units.inv_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (F z)⁻¹]
  intro c d hd
  have hd' : ((F z)⁻¹ * deriv F z) c d = 0 := h.step z hz hd
  unfold a beams
  rw [← map_inv, beam_val, beam_val, diagonal_mul, mul_diagonal, hd', zero_mul, mul_zero]

private lemma clad_dress (u : s.f.I → GL sh.Wire ℂ) :
    s.K.dial.dress g.wt (linearGerm s.f.V u) =
      linearGerm s.f.V (fun i => g.clad i (u i)) := by
  have hD : linearGerm s.f.V g.beams = s.K.dial.D g.wt := by
    have e : unitGerm s.f.V (base s) = s.K.dial.base := Units.ext rfl
    unfold beams
    rw [linearGerm_beam, e]
    rfl
  unfold clad
  rw [linearGerm_mul, linearGerm_mul, linearGerm_inv, hD]
  rfl

lemma lit {f : s.f.I → ℂ → GL sh.Wire ℂ}
    (h : ∀ᶠ i in s.f.V, Interpolation.Horizontal gr (fun z => (f i z).val))
    (t : ∀ᶠ i in s.f.V, ∀ z ∈ closedBall (0 : ℂ) 1, sh.GradedGLBounds (height s i) g.D (f i z)) :
    Interpolable s.K.tall s.S s.N
      (fun z => g.profile (fun i => f i (z i))) := by
  have tiny : Interpolation.ShrinkingDisk s.f.V gr (fun i z => (g.clad i (f i z)).val) := by
    refine ⟨h.mono fun i hi => g.clad_horizontal i hi, fun ε hε => ?_⟩
    apply MeasurementData.uniform_map
    intro z hz
    have fit : g.Fitted (fun i => f i (z i)) := by
      filter_upwards [t, hz] with i hi hz using hi _ hz
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (g.clad_tendsto fit)).eventually
      (ge_mem_nhds hε)
  let breeze : HorizontalDisc s.f.V sh.Wire := ⟨sh.grade, fun i z => g.clad i (f i z), tiny⟩
  refine Interpolable.swing (d := s.K.dial) ?_ _
  exact MovingFlags.coincidentProfile_interpolable s.m.midscale g.wt_le g.gr_le _
    breeze rfl 1 .one (fun z => (g.clad_dress _).trans (one_mul _).symm)

lemma tame (hu : g.Fitted u) :
    (g.profile u).ScaledTame s.K.tall s.S s.N := by
  refine (g.lit (f := fun i _ => u i) ?_ (hu.mono fun _ hi _ _ => hi)).tame (still _)
  refine .of_forall fun i => ⟨analyticOnNhd_const, fun z _ => ?_⟩
  erw [deriv_const z (u i).val, Matrix.mul_zero]
  exact ShiftHomog.zero

lemma band (hu : g.Fitted u) : (g.read u).Band 0 1 :=
  s.m.bandDial (g.tame hu)

lemma length_eq (hu : g.Fitted u) (hv : g.Fitted v) :
    (g.read u).length = (g.read v).length :=
  (s.m.lengthDial (g.tame hu)).trans (s.m.lengthDial (g.tame hv)).symm

lemma same {b : ℝ} (hb : 1 < b) (hu : g.Fitted u) (hv : g.Fitted v)
    (h : ∀ᶠ i in s.f.V, sh.Close (s.clock.k i ^ b) (u i) (v i)) :
    g.read u = g.read v := by
  refine LimitState.eq_of_length_le
    (s.m.leDial (g.tame hu) (g.tame hv) ?_) (g.length_eq hu hv).ge
  refine MovingFlags.coincidentProfile_arrow s.m.midscale (g.tame hu).dorm (g.tame hv).dorm ?_
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  intro a d
  apply (s.K.tiny_seqGerm (fun i => (u i).val a d - (v i).val a d)).mpr
  intro c _
  have grow := (tendsto_rpow_atTop (sub_pos.mpr hb)).comp s.clock.grows
  filter_upwards [h, grow.eventually (eventually_ge_atTop c)] with i hi hc
  rw [← dist_eq_norm_sub]
  refine (hi a d).trans (Real.exp_le_exp.mpr ?_)
  rw [neg_mul, neg_le_neg_iff]
  apply (le_div_iff₀ (s.clock.k_pos i)).mp
  rw [← Real.rpow_sub_one (s.clock.k_pos i).ne']
  exact hc

lemma coincide (hu : g.Fitted u) (hv : g.Fitted v)
    (h : ∀ᶠ i in s.f.V, sh.Close (height s i) (u i) (v i)) : g.read u = g.read v :=
  g.same (b := 5) (by norm_num) hu hv (h.mono fun i hi => by
    rw [Real.rpow_ofNat]; exact hi)

variable {L : ℕ} [Fact L.Prime] [HasMatrixPermutationModels]

lemma turned (hu : g.Fitted u) (hv : g.Fitted v)
    (M : s.f.I → GL sh.Wire ℤ)
    (jump : ∀ i, GL sh.Wire (MatrixModels.R L (s.band i)))
    (h : ∀ᶠ i in s.f.V,
      GeneralLinearGroup.map (Int.castRingHom _) (M i) = jump i ∧
      v i = GeneralLinearGroup.map (Int.castRingHom ℂ) (M i) * u i) :
    g.read v = LimitState.relabel (fun i => fly (jump i)) (g.read u) := by
  let m (i) := (M i).val
  have he : (matrixGerm s.f.V m).map (glow s.f.V) =
      matrixGerm s.f.V (fun i => (m i).map (Int.castRingHom ℂ)) := rfl
  have e : (matrixGerm s.f.V m).map (glow s.f.V) * (linearGerm s.f.V u).val =
      (linearGerm s.f.V v).val := by
    rw [he, linearGerm_val, linearGerm_val, ← matrixGerm_mul]
    refine matrixGerm_congr (h.mono fun i hi => ?_)
    exact congrArg Units.val hi.2.symm
  have arrow := MovingFlags.coincidentProfile_arrow (k := sh.grade) (M := matrixGerm s.f.V m)
    (g := linearGerm s.f.V u) (h := linearGerm s.f.V v)
    s.m.midscale (g.tame hu).dorm (g.tame hv).dorm
    (by rw [e, sub_self]; exact .zero)
  refine (s.mirrorWidth.relabel_fly_eq_of_length jump ?_ (g.length_eq hu hv).ge).symm
  apply (s.fits.maps_approximateAction_of_scaled L s.m (g.tame hu) (g.tame hv) arrow).congr
  exact h.mono fun i hi => congrArg Units.val hi.1

end Gauge

/-! ## Single hop

Two endpoints indexed by Bool (`false` source, `true` destination).
Choose labels for each of the four ordered endpoint pairs. At the macro level prove the return identities for
**any** family of labels passing their tests.
-/

structure Hop (s : MeasurementStage j) (sh : Shape) where
  code : s.f.I → sh.Code
  dir : sh.Q
  nominal : Bool → s.f.I → sh.Q → ℂ
  actual : Bool → s.f.I → ℕ → sh.Q → ℂ

variable {s : MeasurementStage j} {sh : Shape} {C : ℕ}

/-- Gauge with `MarkedDisk` service for code cap exponent C. -/
def Gauge.Seaworthy (g : Gauge s sh) (C : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.f.V, DiskEstimates sh C g.D ε (height s i)

namespace Hop

open Shape OAI.Analysis

variable (h : Hop s sh)

structure Rated (C : ℕ) : Prop where
  cap : ∀ᶠ i in s.f.V, sh.CodeBounds (h.code i) (height s i ^ C)
  port (a) : ∀ᶠ i in s.f.V, sh.AdmissibleEndpoint (h.code i) (height s i) (h.nominal a i)
  drift (a) : ∀ᶠ i in s.f.V, Tendsto (h.actual a i) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 (h.nominal a i))
  along (i a b) : EqOutside h.dir (h.nominal a i) (h.nominal b i)
  along' (i n a b) : EqOutside h.dir (h.actual a i n) (h.actual b i n)

abbrev frame (a : Bool) (i : s.f.I) : GL sh.Wire ℂ :=
  sh.flag (h.code i) (h.nominal a i)

abbrev picture (g : Gauge s sh) a := g.read (h.frame a)

abbrev tag (L : ℕ) (i : s.f.I) :=
  sh.Label (h.code i) h.dir (s.rootsOfUnityOrder L (s.f.n i))

variable {h} {g : Gauge s sh}

lemma Rated.fitted (r : h.Rated C) (hg : g.Seaworthy C) (a) :
    g.Fitted (h.frame a) := by
  filter_upwards [hg 1 one_pos, r.cap, r.port a] with i s hc hp using s.port hc hp

variable {L : ℕ} [Fact L.Prime] {ε : ℝ}

abbrev tests (h : Hop s sh) (g : Gauge s sh) (ε : ℝ) a b i (t : h.tag L i) :=
  HasHorizontalDisk ε (height s i) g.D (h.nominal a i) (h.nominal b i) t

private lemma enough_girth (g : Gauge s sh) (L : ℕ) [Fact L.Prime] :
    ∀ᶠ i in s.f.V, height s i ^ g.D ≤ (s.rootsOfUnityOrder L (s.f.n i) : ℝ) := by
  have e : (g.E : ℝ) < 2 * s.R := by
    have := g.room
    have := s.R_big
    exact_mod_cast show g.E < 2 * s.R by unfold Gauge.E; omega
  filter_upwards [s.f.tendsto.eventually ((s.rootsOfUnityOrder_growth L).hi.gt e)] with i hi
  rw [Real.rpow_natCast] at hi
  unfold height
  rw [← pow_mul]
  exact hi.le

lemma Rated.menu (r : h.Rated C) (hg : g.Seaworthy C) (hε : 0 < ε) a b :
    ∀ᶠ i in s.f.V, ∃ (m : Finset (h.tag L i)) (B : ℝ),
      (∀ t ∈ m, h.tests g ε a b i t) ∧
      ∀ᶠ n in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, HasLogDisks (height s i) B m (h.actual a i n) (h.actual b i n) := by
  filter_upwards [hg ε hε, enough_girth g L, r.cap, r.port a, r.port b,
    r.drift a, r.drift b] with i v he hc ha hb da db
  obtain ⟨m, hm⟩ := v.menu _ _ he hc ha hb (r.along i a b)
  obtain ⟨B, hB⟩ := hm.fetch
  refine ⟨m, B, hm.test, ?_⟩
  filter_upwards [(da.prodMk_nhds db).eventually hB] with n hn using hn (r.along' i n a b)

lemma Rated.disk [HasMatrixPermutationModels] (r : h.Rated C) (hg : g.Seaworthy C)
    {a b} (t : ∀ i, h.tag L i)
    (ht : ∀ᶠ i in s.f.V, h.tests g ε a b i (t i)) :
    ∃ c, Disc c ∧ c 0 = h.picture g b ∧
      ∀ z : s.f.I → Circle, (∀ᶠ i in s.f.V, z i ∈ (t i).good) →
        c (rim z) = LimitState.relabel (fun i => fly ((t i).jump (z i))) (h.picture g a) := by
  obtain ⟨f, hf⟩ := (ht.mono fun _ h => h.runs).choice
  let F (z : DiscPoints s.f.I) := fun i => f i (z i)
  have fit z : g.Fitted (F z) := hf.mono fun i hi => hi.trims _ (z i).2
  refine ⟨fun z => g.read (F z), s.m.disc (g.lit (hf.mono fun _ h => h.horiz)
    (hf.mono fun _ h => h.trims)), g.coincide (fit _) (r.fitted hg _) (hf.mono fun _ h =>
      h.start), ?_⟩
  intro z hz
  obtain ⟨u, hu⟩ := ((hf.and hz).mono fun i hi => hi.1.exit _ hi.2).choice
  obtain ⟨M, hM⟩ := (hu.mono fun i hi => hi.2.2).choice
  have fu : g.Fitted u := hu.mono fun _ hi => hi.1
  have e : g.read u = h.picture g a :=
    g.coincide fu (r.fitted hg _) (hu.mono fun _ hi => hi.2.1)
  rw [← e]
  exact g.turned fu (fit _) M _ hM

end Hop

end OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction
