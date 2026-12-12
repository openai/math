module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs.ControlledArcs
import OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs.DenominatorBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.AlgebraicHeightBounds
import OAI.NumberTheory.Transcendence.PeriodRelations.Dwork.Roth.Weight
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Exponential lifts of arithmetic arcs

Near the identity in a complex Banach algebra, a local analytic logarithm gives
an exact exponential reparametrization. A bound for the Taylor remainder controls
the error between this lift and the polynomial graph.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs

open Filter Asymptotics Polynomial
open scoped Topology Mass OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {I A : Type}

local notation "ex" => NormedSpace.exp
local notation "τ" => tatePeriod

/-! ## Banach algebra exponential -/

section

variable [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

lemma d_exp :
    HasStrictFDerivAt ex (ContinuousLinearEquiv.refl ℂ A : A →L[ℂ] A) 0 :=
  hasStrictFDerivAt_exp_zero

def branch : A → A := d_exp.localInverse _ _ _

variable {F : Filter I} {x y : I → A}

lemma branch_tends (hx : Tendsto x F (𝓝 1)) :
    Tendsto (fun i => branch (x i)) F (𝓝 0) := by
  have h := (d_exp (A := A)).to_localInverse.continuousAt.tendsto
  rw [d_exp.localInverse_apply_image, NormedSpace.exp_zero] at h
  exact h.comp hx

lemma branch_spec (hx : Tendsto x F (𝓝 1)) :
    ∀ᶠ i in F, ex (branch (x i)) = x i :=
  hx.eventually (by simpa using (d_exp (A := A)).eventually_right_inverse)

lemma branch_approx (hx : Tendsto x F (𝓝 1)) (hy : Tendsto y F (𝓝 0)) :
    (fun i => branch (x i) - y i) =O[F] (fun i => x i - ex (y i)) := by
  have h := (d_exp (A := A)).to_localInverse.isBigO_sub.comp_tendsto
    (Tendsto.prodMk_nhds (by simpa using hx) (d_exp.continuousAt.tendsto.comp hy))
  exact h.congr' ((hy.eventually d_exp.eventually_left_inverse).mono fun _ hi =>
    congrArg (_ - ·) hi) .rfl

variable [NormedAlgebra ℚ A] (π : A →ₐ[ℂ] ℂ)

local notation "ι" => algebraMap ℂ A

/-- Properties of a move. -/
structure Motion (a w : A) : Prop where
  residue : π w = 0
  point : ‖π a‖ ≤ 2
  log : ‖Complex.log (π a)‖ ≤ 2
  cost : ‖w‖ ≤ 1
  increment : τ • w + ι (Complex.log (π a)) = branch a
  move : π a • ex (τ • w) = a

lemma motion (hπ : Continuous π) (hx : Tendsto x F (𝓝 1)) :
    ∀ᶠ i in F, ∃ w, Motion π (x i) w := by
  let b (i) := branch (x i)
  have bp := (hπ.tendsto _).comp (branch_tends hx)
  rw [_root_.map_zero] at bp
  have xp := (hπ.tendsto _).comp hx
  rw [_root_.map_one] at xp
  let w (i) := τ⁻¹ • (b i - ι (π (b i)))
  have wp : Tendsto w F (𝓝 0) := by
    simpa using tendsto_const_nhds (x := τ⁻¹) |>.smul <|
      (branch_tends hx).sub (((continuous_algebraMap ℂ A).tendsto _).comp bp)
  have pim := (Complex.continuous_im.tendsto _).comp bp
  rw [Complex.zero_im] at pim
  filter_upwards [branch_spec hx,
    pim.eventually (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos),
    xp.norm.eventually (ge_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < 2)),
    bp.norm.eventually (ge_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 2)),
    wp.norm.eventually (ge_mem_nhds (by simp : ‖(0 : A)‖ < 1))]
      with i he hi hx' hb hw
  have he' : ex (π (b i)) = π (x i) := by
    rw [← NormedSpace.map_exp π hπ]
    exact congrArg π he
  have hl : Complex.log (π (x i)) = π (b i) := by
    rw [← he', ← Complex.exp_eq_exp_ℂ]
    exact Complex.log_exp hi.1 hi.2.le
  have inc : τ • w i + ι (π (b i)) = b i := by
    unfold w; rw [smul_inv_smul₀ tatePeriod_ne_zero, sub_add_cancel]
  refine ⟨w i, by simp [w], hx', by rwa [hl], hw, by rwa [hl], ?_⟩
  rw [← he', Algebra.smul_def, NormedSpace.map_exp ι (continuous_algebraMap ..),
    ← NormedSpace.exp_add, add_comm, inc]
  exact he

end

lemma E_error [NormedCommRing A] [NormedAlgebra ℚ A] [NormOneClass A]
    [CompleteSpace A] {x : A} (hx : ‖x‖ ≤ 1/2) (m : ℕ) :
    ‖E (m + 1) x - ex x‖ ≤ ‖x‖ ^ m := by
  have h : ‖x‖ < 1 := hx.trans_lt (by norm_num)
  refine (norm_sub_le_of_geometric_bound_of_hasSum (C := 1) h ?_
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) x) _).trans ?_
  · intro n
    rw [norm_smul, norm_inv, ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast]
    exact mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast n.factorial_pos))
      (norm_pow_le ..) (norm_nonneg _) zero_le_one
  · rw [one_mul, pow_succ, div_le_iff₀ (sub_pos.mpr h)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ## Scales -/

variable {c : GrowthScale I}

def gap (c : GrowthScale I) (i) := c.k i ^ (2 * c.a / 3)
def rad (c : GrowthScale I) (i) := Real.exp (-gap c i)
def err (c : GrowthScale I) (i) := Real.exp (-(c.k i ^ (1 + c.a / 10)))

lemma rad_le (c : GrowthScale I) (i) : rad c i ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (c.kpow_pos i _).le)

lemma err_lim (c : GrowthScale I) : Tendsto (err c) c.U (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (c.kpow_grows (by have := c.a_pos; positivity))

lemma absorbs [Norm A] {x : I → A} {f g u : I → ℝ} {d e : ℝ}
    (hf : c.HasPowerOrder f d) (hg : c.Rate g e) (hd : 0 < d) (he : e < d)
    (hu : c.ExpRate u e)
    (hx : ∀ᶠ i in c.U, ‖x i‖ ≤ u i * Real.exp (-f i)) :
    x =o[↑c.U] (fun i => Real.exp (-g i)) := by
  have h : (fun i => Real.exp (Real.log (1 + ‖u i‖) + -f i)) =o[↑c.U]
      (fun i => Real.exp (-g i)) := by
    apply Real.isLittleO_exp_comp_exp_comp.mpr
    refine ((hf.add_rate (hg.add hu.size).neg he).grows hd).congr fun i => ?_
    ring
  refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨1, ?_⟩) h
  filter_upwards [hx] with i hi
  rw [one_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.exp_add, Real.exp_log (by positivity)]
  exact hi.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) (Real.exp_nonneg _))

lemma charge_err [Norm A] {x : I → A} (h : x =o[↑c.U] err c) :
    ∀ᶠ i in c.U, ‖x i‖ ≤ err c i := by
  filter_upwards [h.bound one_pos] with i hi
  rwa [one_mul, Real.norm_of_nonneg (show 0 ≤ err c i from Real.exp_nonneg _)] at hi

lemma allowed [SeminormedAddCommGroup A] {x : I → A}
    (h : c.ExpRate x (target c)) : ∀ᶠ i in c.U, ‖x i‖ ≤ Real.exp (c.k i) := by
  simpa only [Real.rpow_one] using h.norm_le (target_lt c)

lemma alg_rate {x : ℂ} (hx : IsAlgebraic ℚ x)
    (σ : I → OAI.NumberTheory.Transcendence.Schanuel.Places.Arch) :
    c.ExpRate (fun i => σ i x) 0 := by
  obtain ⟨b, hb⟩ := ((PeriodRelations.Dwork.Roth.finite_conj hx).image (norm : ℂ → ℝ)).bddAbove
  exact (c.expRate_const b le_rfl).of_bound
    (.of_forall fun i => hb ⟨_, ⟨σ i, rfl⟩, rfl⟩)

variable {p R n w L : ℕ} [Fact p.Prime] {d : InterpolationContext p R}
    {z : Fin n → ℂ_[p]} {tc : ℂ} {P : Packet c z d.t tc L}
    {stamp : I → Fin w → MvPolynomial (Coord n) ℤ}

local notation "ρ" => target c

/-- `J`-th order suppression at `rad` comfortably beats both
mass growth and required accuracy. -/
lemma ArcJetFamily.amplify [Norm A] (s : ArcJetFamily d P stamp) {x : I → A} {u : I → ℝ}
    (hu : c.ExpRate u ρ)
    (hx : ∀ᶠ i in c.U, ‖x i‖ ≤ u i * rad c i ^ s.J i) :
    x =o[↑c.U] err c := by
  have ha := c.a_pos
  refine absorbs (s.length.mul (c.rpow_hasPowerOrder (2 * c.a / 3)))
    (c.kpow_rate (1 + c.a / 10)) (by unfold target; linarith)
    (by unfold target; linarith) (hu.mono (by unfold target; linarith)) ?_
  filter_upwards [hx] with i hi
  rw [← mul_neg, Real.exp_nat_mul]
  exact hi

/-! ## Archimedean error estimates -/

/-- Sequence of archimedean tests. -/
structure ArchimedeanTests (s : ArcJetFamily d P stamp) (A : Type) [Norm A] where
  σ : I → OAI.NumberTheory.Transcendence.Schanuel.Places.Arch
  price : ∀ᶠ i in c.U, ∀ j, ‖σ i (P.b i j)‖ ≤ Real.exp (c.k i ^ (c.a / 100))
  T : I → A
  radially : ∀ᶠ i in c.U, ‖T i‖ ≤ rad c i

namespace ArchimedeanTests

variable {s : ArcJetFamily d P stamp}

section

variable [Norm A] (r : ArchimedeanTests s A)

def curve (i j) := ((s.S i).path tc (P.b i) j).map (r.σ i).toAlgHom.toRingHom

lemma payment (j) : c.ExpRate (fun i => r.σ i ((s.S i).pad tc (P.b i) j)) ρ := by
  have pb : c.ExpRate (fun i => r.σ i (P.b i j)) ρ :=
    GrowthScale.expRate_of_exp (target_nn c) ((c.kpow_rate (c.a / 100)).mono
      (by unfold target; linarith only [c.a_lt])) (r.price.mono fun _ h => h j)
  have h := ((s.Xi_plot j).aeval (fun _ => (norm_algebraMap' ℂ _).le)
    (x := fun i _ => r.σ i tc) (fun _ => alg_rate s.tc_alg _) le_rfl
      (add_nonneg (target_nn c) le_rfl)).mono (add_zero _).le
  refine ((pb.sub h).mul (s.exp_pow_J (alg_rate s.tc_alg.inv r.σ))).congr
    (.of_forall fun i => ?_)
  dsimp only
  rw [ArcJetFamily.Xm, mv_eval, map_inv₀, inv_pow]
  exact (((s.S i).pad_map _ _ (r.σ i).toAlgHom j).trans
    (div_eq_mul_inv ..)).symm

local notation "cpx" => algebraMap ℚ ℂ

lemma curve_eq (i j) : r.curve i j =
    ((s.S i).Xi j).map cpx + monomial (s.J i) (r.σ i ((s.S i).pad tc (P.b i) j)) :=
  (s.S i).path_map _ _ (r.σ i).toAlgHom _

lemma cpx_rate {f : I → ℚ[X]} (h : c.ExpRate f ρ) :
    c.ExpRate (fun i => (f i).map cpx) ρ :=
  h.of_norm_le (.of_forall fun _ => Mass.map_le (fun _ => (norm_algebraMap' ℂ _).le) _)

lemma curve_rate (j) : c.ExpRate (fun i => r.curve i j) ρ := by
  simp only [curve_eq]
  exact (cpx_rate (s.Xi_rate j)).add
    ((r.payment j).of_norm_le (.of_forall fun _ => (Mass.mono ..).le))

lemma curve_jet (i j) : jet (s.J i) (r.curve i j) =
    jet (s.J i) (((s.S i).Xi j).map cpx) := by
  rw [curve_eq, jet_eq, add_sub_cancel_left, ← C_mul_X_pow_eq_monomial]
  exact dvd_mul_left ..

end

/-! ## Evaluate in A -/

variable [NormedCommRing A] [NormedAlgebra ℂ A] [NormOneClass A] (r : ArchimedeanTests s A)

def pathValue (j) (i) := aeval (r.T i) (r.curve i j)

lemma high_order {f g : I → ℂ[X]}
    (hf : c.ExpRate f ρ) (hg : c.ExpRate g ρ)
    (h : ∀ i, jet (s.J i) (f i) = jet (s.J i) (g i)) :
    (fun i => aeval (r.T i) (f i) - aeval (r.T i) (g i)) =o[↑c.U] err c := by
  refine s.amplify (hf.sub hg).norm ?_
  filter_upwards [r.radially] with i hi
  rw [← map_sub]
  refine (Mass.aeval_high (fun _ => (norm_algebraMap' A _).le) (hi.trans (rad_le c i))
    (jet_eq.mp (h i))).trans ?_
  gcongr

variable [NormedAlgebra ℚ A]

/-- Payload truncation error. -/
lemma marked (j) :
    (fun i => MvPolynomial.aeval (fun _ => r.T i) (s.Xm i j) - r.pathValue j i)
      =o[↑c.U] err c := by
  simpa only [ArcJetFamily.Xm, mv_eval, pathValue, aeval_map_algebraMap] using
    r.high_order (cpx_rate (s.Xi_rate j)) (r.curve_rate j) (fun i => (r.curve_jet i j).symm)

/-- Division relation error. -/
lemma charge (j) :
    (fun i => MvPolynomial.aeval (fun _ => r.T i) (mv d.g) ^ R *
      MvPolynomial.aeval (fun _ => r.T i) (s.Qm i j) -
        MvPolynomial.aeval (fun k => r.pathValue k i) (stamp i j)) =o[↑c.U] err c := by
  refine (r.high_order
    ((c.expRate_const (d.P.map (algebraMap ℤ ℂ)) (target_nn c)).mul
      (cpx_rate (s.Q_rate j)))
    (s.stamp_rate r.curve_rate j)
    (fun i => (s.S i).Q_lift (fun k => (r.curve_jet i k).symm) (stamp i j))).congr ?_ (fun _ => rfl)
  intro i
  rw [_root_.map_mul, aeval_map_algebraMap, aeval_map_algebraMap,
    InterpolationContext.P, _root_.map_pow, carry, ArcJetFamily.Qm, mv_eval, mv_eval]
  rfl

omit [NormedAlgebra ℂ A] in
lemma limit {f : I → MvPolynomial Unit ℚ} (h : c.ExpRate f ρ) :
    ∀ᶠ i in c.U, ‖MvPolynomial.aeval (fun _ => r.T i) (f i)‖ ≤ Real.exp (c.k i) := by
  filter_upwards [r.radially, allowed h] with i hi hb
  exact le_trans (MvPolynomial.norm_eval₂Hom_le (fun _ => (norm_algebraMap' A _).le)
    (fun _ => hi.trans (rad_le c i)) _) hb

/-- Error to untrimmed graph-polynomial parametrization. -/
lemma to_raw (j) :
    (fun i => r.pathValue j i - aeval (r.T i) ((s.S i).raw (s.J i) j)) =o[↑c.U] err c := by
  simpa only [pathValue, aeval_map_algebraMap] using
    r.high_order (r.curve_rate j) (cpx_rate (s.raw_rate j)) (fun i =>
      (r.curve_jet i j).trans (jet_map ((s.S i).Xi_raw _) _))

section

omit [NormedAlgebra ℂ A]

def signal (j) (i) := aeval (r.T i) ((s.S i).Z j)

lemma signal_bound (j) :
    ∀ᶠ i in c.U, ‖r.signal j i‖ ≤ ‖(s.S i).Z j‖ * Real.exp (-gap c i) := by
  filter_upwards [r.radially] with i hi
  refine (Mass.aeval_high (fun _ => (norm_algebraMap' A _).le)
    (hi.trans (rad_le c i)) (J := 1) (by rw [pow_one]; exact (s.S i).Z_zero _)).trans ?_
  rw [pow_one]
  exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)

lemma signal_tends (j) : Tendsto (r.signal j) c.U (𝓝 0) := by
  have hd : 0 < 2 * c.a / 3 := by have := c.a_pos; positivity
  exact (absorbs (c.rpow_hasPowerOrder _) (c.sub_const 0) hd hd
    (s.Z_poly j).expRate.norm (r.signal_bound j)).tendsto_zero_of_tendsto tendsto_const_nhds

lemma exp_error [CompleteSpace A] (j) :
    (fun i => aeval (r.T i) ((s.S i).raw (s.J i) (.inl j)) - ex (r.signal j i)) =o[↑c.U] err c := by
  refine s.amplify (s.exp_pow_J (s.Z_poly j).expRate.norm) ?_
  filter_upwards [r.signal_bound j, (r.signal_tends j).norm.eventually
    (ge_mem_nhds (by norm_num : ‖(0 : A)‖ < 1/2))] with i hi hx
  rw [Strip.raw, Sum.elim_inl, map_E, ← mul_pow]
  exact (E_error hx _).trans (pow_le_pow_left₀ (norm_nonneg _) hi _)

end

lemma right (j) :
    (fun i => r.pathValue (.inr j) i - (1 + r.signal j i)) =o[↑c.U] err c := by
  simpa only [Strip.raw, Sum.elim_inr, _root_.map_add, _root_.map_one, signal]
    using r.to_raw (.inr j)

variable [CompleteSpace A]

lemma left (j) :
    (fun i => r.pathValue (.inl j) i - ex (r.signal j i)) =o[↑c.U] err c := by
  simpa only [sub_add_sub_cancel] using (r.to_raw (.inl j)).add (r.exp_error j)

lemma tends (j) : Tendsto (r.pathValue j) c.U (𝓝 1) := by
  cases j with
  | inl j =>
    simpa [Function.comp_def] using
      ((r.left j).tendsto_zero_of_tendsto (err_lim c)).add
        ((NormedSpace.exp_continuous.tendsto _).comp (r.signal_tends j))
  | inr j =>
    simpa using ((r.right j).tendsto_zero_of_tendsto (err_lim c)).add
      ((r.signal_tends j).const_add 1)

/-- Left log is close to right increment from 1. -/
lemma graph (j) :
    (fun i => branch (r.pathValue (.inl j) i) - (r.pathValue (.inr j) i - 1)) =o[↑c.U] err c :=
  (((branch_approx (r.tends _) (r.signal_tends j)).trans_isLittleO (r.left j)).sub (r.right j)).congr
    (fun _ => by abel) (fun _ => rfl)

variable (π : A →ₐ[ℂ] ℂ)

omit [NormOneClass A] [NormedAlgebra ℚ A] [CompleteSpace A] in
lemma base_eval (i) :
    s.base.arc i (r.σ i) (π (r.T i)) = fun j => π (r.pathValue j i) := by
  funext j
  rw [pathValue, ← aeval_algHom_apply]
  exact (eval_map _ _).symm

lemma result (hπ : Continuous π) :
    ∀ᶠ i in c.U, ∃ W : Coord n → A, (∀ j, π (W j) = 0) ∧
      Near (Real.exp (c.k i)) (err c i) R (stamp i) (mv d.g) (s.Xm i) (s.Qm i)
        (s.base.arc i (r.σ i) (π (r.T i))) (r.T i) W := by
  filter_upwards [
    eventually_all.mpr (fun j => motion π hπ (r.tends j)),
    eventually_all.mpr (fun j => r.limit (s.Xi_plot j).size),
    eventually_all.mpr (fun j => r.limit (s.Q_plot j).size),
    eventually_all.mpr (fun j => charge_err (r.marked j)),
    eventually_all.mpr (fun j => charge_err (r.charge j)),
    eventually_all.mpr (fun j => charge_err (r.graph j))]
    with i hm hX hQ hk hc hg
  choose W h using hm
  rw [r.base_eval π]
  have moved_ok : moved (fun j => π (r.pathValue j i)) W = fun j => r.pathValue j i :=
    funext fun j => (h j).move
  exact ⟨W, fun j => (h j).residue, {
    point j := (h j).point
    log j := (h j).log
    increment j := (h j).cost
    norm_Xbar := hX
    norm_Q := hQ
    graph j := by rw [moved_ok, (h _).increment]; exact hg j
    marked j := by rw [moved_ok]; exact hk j
    charge j := by rw [moved_ok]; exact hc j }⟩

end ArchimedeanTests

lemma ArcJetFamily.output (s : ArcJetFamily d P stamp) (ht : aeval tc d.g = 0) :
    Nonempty (ControlledArc R P stamp) := by
  refine ⟨{
    base := s.base
    D0 := s.D0
    denom _ := rfl
    g := mv d.g
    root := by rwa [mv_eval]
    g0 := by rw [mv_eval]; simpa [coeff_zero_eq_eval_zero] using d.g0
    Xbar := s.Xm
    Q := s.Qm
    cost_Xbar := s.Xi_cost
    cost_Q := s.Q_cost
    arch := ?_ }⟩
  intro A _ _ _ _ _ π hπ
  let _ : NormedAlgebra ℚ A :=
    ⟨fun q x => by rw [← algebraMap_smul ℂ, norm_smul, norm_algebraMap']⟩
  -- Uniformize: a sequence of bad tests would yield a run that still succeeds eventually.
  by_contra h
  rw [← Ultrafilter.eventually_not] at h
  simp only [not_forall] at h
  obtain ⟨b, hb, h⟩ := eventually_iff_exists_mem.mp h
  choose! σ hσ T hT hf using h
  let r : ArchimedeanTests s A := ⟨σ, eventually_of_mem hb hσ, T, eventually_of_mem hb hT⟩
  have hp : Continuous π :=
    (AddMonoidHomClass.lipschitz_of_bound π 1 (by simpa using hπ)).continuous
  obtain ⟨i, hi, good⟩ := ((eventually_mem_set.mpr hb).and (r.result π hp)).exists
  exact hf i hi good

/-! ## Scaling and packet selection -/

public theorem HasControlledArcs.holds : HasControlledArcs := by
  constructor
  intro p n _ z hz R hR e
  obtain ⟨d, j, hj⟩ := InterpolationContext.strokes z hz R hR
  let tc := e.symm d.t
  have ht : e tc = d.t := e.apply_symm_apply _
  have htc : tc ≠ 0 := (_root_.map_ne_zero e.symm).mpr d.t_ne
  have hr : aeval tc d.g = 0 := by
    change aeval ((e.symm.toAlgHom.restrictScalars ℤ) d.t) d.g = 0
    rw [aeval_algHom_apply, d.root, _root_.map_zero]
  have ha : IsAlgebraic ℚ tc :=
    (show IsIntegral ℤ tc from ⟨d.g, d.monic, hr⟩).tower_top.isAlgebraic
  refine ⟨j, tc, ha, ?_⟩
  rw [ht]
  intro I c L P w stamp hdeg hm hv
  obtain ⟨C, hC⟩ := ProductFormula.alg_height ha
  exact ArcJetFamily.output (d := d) {
    tc_ne := htc
    tc_alg := ha
    tc_height := (c.sub_const C).of_le (.of_forall fun _ =>
      ⟨OAI.NumberTheory.Transcendence.Schanuel.Places.Law.h_nonneg .., hC _⟩)
    tiny l := ⟨hdeg l, hm l⟩
    vanish := hv
    J i := ⌈c.k i ^ target c⌉₊
    length := (c.rpow_hasPowerOrder _).ceil (target_nn c)
    S i := ⟨Nat.ceil_pos.mpr (c.kpow_pos ..), fun k => (hj _ k).some⟩ } hr

end OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs
