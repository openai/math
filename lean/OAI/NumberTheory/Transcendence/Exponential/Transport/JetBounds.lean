module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.ChartTable
public import OAI.NumberTheory.Transcendence.Exponential.Transport.CubeApprox
import OAI.NumberTheory.Transcendence.Exponential.Transport.JetHeight
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Series

/-!
# Bounds for jet requests on the peak grids

Invariant differentiation acts on a wave through the dressed
frequency. Thus approximation by sums of waves gives approximation
of all requested jets. We use fixed-radius ball approximation
and a Cauchy estimate per jet level. Again the bounds are deliberately
loose in the degree.

Similarly p-adic transfer through adapter tests using iterated dual
numbers. We pay a fixed norm loss per differentiation to preserve
bounded coordinates of shifted Artin points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive

open Jet Adapter MvPolynomial Matrix Groups Metric Filter

variable {K : IntermediateField ℚ ℂ} [NumberField K]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Peak K ι) (U : Chart P)

/-- Table in the geometric Lie frame. -/
def table := chartTable U P.dGeom

/-- Complex table. -/
def tableC := mapTable (algebraMap qbar ℂ) (table P U)

variable {W : Drive.Vertex K ι} (hw : P.IsLetter W)

def dir (i : ι) : ι → ℂ :=
  (P.Ω⁻¹).val *ᵥ Pi.single i 1

private lemma basis_dir (i) :
    cubeBasis P (dir P i) = AGp.extendBasis _ P.dGeom i := by
  rw [cubeBasis_apply,dir,mulVec_mulVec]
  simp [Matrix.one_apply]

include hw in
private lemma rate_dir (q : ι → ℂ) (i) :
    tatePeriod * dotProduct q (dir P i) = (W.P.val *ᵥ q) i := by
  obtain ⟨V,h,rfl⟩ := hw
  rw [Drive.Vertex.dualTate_P,h.period]
  rw [Units.val_smul,glDual_val,smul_mulVec,mulVec_transpose,dir,dotProduct_mulVec,
    dotProduct_single,mul_one]
  rfl

section
variable [AGp.ExpTheory]
    {x : ι → ℂ} (hx : x ∈ domain P U)
include hx

private lemma eval_diff (i) (f : MvPolynomial U.I ℂ) :
    eval (coord P U x) (diff (tableC P U) i f) =
      fderiv ℂ (fun z => eval (coord P U z) f) x (dir P i) := by
  have dx (j) : DifferentiableAt ℂ (fun z => coord P U z j) x :=
    (analyticAt_pi_iff.mp (analyticAt_coord P U hx) j).differentiableAt
  have dj (j) : eval (coord P U x) (tableC P U i j) =
      fderiv ℂ (fun z => coord P U z j) x (dir P i) := by
    rw [fderiv_apply (analyticAt_coord P U hx).differentiableAt]
    change _ = fderiv ℂ (coord P U) x (dir P i) j
    rw [fderiv_coord P U hx,basis_dir]
    exact (derivRaw_chart_map U P.dGeom _ (by simp [Peak.fiber]) (P.cube x) hx i j).symm
  have df (f) := (analyticAt_eval_coord P U f hx).differentiableAt
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add a b ha hb =>
    simp only [map_add,ha,hb,fderiv_fun_add (df a) (df b),_root_.add_apply]
  | mul_X a j ha =>
    simp only [Derivation.leibniz,diff_X,smul_eq_mul,map_add,map_mul,eval_X,ha,dj,
      fderiv_fun_mul (df a) (dx j)]
    rfl

end

variable {A : Type} (s : Finset A) (q : A → ι → ℂ)

private def delta (f : MvPolynomial U.I ℂ) (c : A → ℂ) (x : ι → ℂ) : ℂ :=
  eval (coord P U x) f - ∑ a ∈ s, c a * wave (q a) x

private def dressCoeff (W : Drive.Vertex K ι) (i : Option ι) (c : A → ℂ) (a : A) : ℂ :=
  c a * pad (W.P.val *ᵥ q a) i

variable [AGp.ExpTheory]

private lemma diff_delta {x} (hx : x ∈ domain P U) (f c) :
    DifferentiableAt ℂ (delta P U s q f c) x :=
  (analyticAt_eval_coord P U f hx).differentiableAt.sub
    (DifferentiableAt.fun_sum fun _ _ => (analyticAt_wave ..).differentiableAt.const_mul _)

include hw

private lemma step_delta {x} (hx : x ∈ domain P U) (i f c) :
    delta P U s q (diff (tableC P U) i f) (dressCoeff q W (some i) c) x =
      fderiv ℂ (delta P U s q f c) x (dir P i) := by
  have dw (a) := (analyticAt_wave (q a) x).differentiableAt
  have ds (a) (_ : a ∈ s) := (dw a).const_mul (c a)
  unfold delta
  rw [fderiv_fun_sub (analyticAt_eval_coord P U f hx).differentiableAt
      (DifferentiableAt.fun_sum ds),
    fderiv_fun_sum ds, eval_diff P U hx, _root_.sub_apply,
    _root_.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fderiv_const_mul (dw a), _root_.smul_apply, fderiv_wave,
    rate_dir P hw, smul_eq_mul,dressCoeff,pad]
  ring

variable {d : ℕ}
  (hd : Fintype.card ι ≤ d)
  (hv : ∀ i, 2*‖dir P i‖ ≤ Real.exp d)

include hv

private lemma bound_delta {x} (f c) (e : ℝ)
    (he : ∀ z ∈ ball x (Real.exp (-(d:ℝ))), z ∈ domain P U ∧
      ‖delta P U s q f c z‖ ≤ Real.exp e)
    (i : Option ι) :
    ‖delta P U s q (act (tableC P U) i f) (dressCoeff q W i c) x‖ ≤
      Real.exp (e + 2*d) := by
  have hx := he x (mem_ball_self (Real.exp_pos _))
  cases i with
  | none =>
    rw [act_none, show dressCoeff q W none c = c from funext fun _ => mul_one _]
    exact hx.2.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  | some i =>
    rw [act_some, step_delta P U hw s q hx.1]
    apply le_trans (ContinuousLinearMap.le_opNorm ..)
    have h := norm_fderiv_le (Real.exp_pos _)
      (fun z hz => (diff_delta P U s q (he z hz).1 f c).differentiableWithinAt)
      (fun z hz => (he z hz).2)
    refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
    rw [Real.exp_neg,div_inv_eq_mul,two_mul (d:ℝ),Real.exp_add,Real.exp_add]
    calc
      _ = Real.exp e * (Real.exp d * (2 * ‖dir P i‖)) := by ring
      _ ≤ _ := by gcongr; exact hv _

/-- Requested value on an expansion by waves. -/
def packet (W : Drive.Vertex K ι) (x : ι → ℂ)
    (c : A → ℂ) (r : MvPolynomial ι ℂ) : ℂ :=
  ∑ a ∈ s, c a * wave (q a) x * eval (W.P.val *ᵥ q a) r

omit [NumberField K] hv hw [AGp.ExpTheory] in
private lemma packet_rec (x c r) (n : ℕ) :
    ∑ i, packet s q W x (dressCoeff q W i c) (lower n i r) =
      n * packet s q W x c r := by
  unfold packet
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [mul_left_comm (n:ℂ),← sum_lower, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold dressCoeff; ring

include hd

private lemma near_packet_raw {x} {n : ℕ} (hn : n ≤ d)
    (f c) (e : ℝ)
    (he : ∀ z ∈ ball x ((n+1 : ℝ)*Real.exp (-(d:ℝ))), z ∈ domain P U ∧
      ‖delta P U s q f c z‖ ≤ Real.exp e)
    {r : MvPolynomial ι ℂ} (hr : r.totalDegree ≤ n)
    {a : ℝ} (ha : ∀ m, ‖coeff m r‖ ≤ Real.exp a) :
    ‖raw (tableC P U) (coord P U x) n r f - n.factorial * packet s q W x c r‖ ≤
      Real.exp (e + a + n * (4*d)) := by
  induction n generalizing f c e r a with
  | zero =>
    rw [raw_zero,totalDegree_eq_zero_iff_eq_C.mp (by omega : r.totalDegree = 0)]
    simp only [packet, eval_C, ← Finset.sum_mul, Nat.factorial_zero,Nat.cast_one,one_mul,
      Nat.cast_zero,zero_mul,add_zero]
    rw [mul_comm (coeff 0 r), ← sub_mul, norm_mul, Real.exp_add]
    exact mul_le_mul (he x (mem_ball_self (by positivity))).2 (ha 0)
      (norm_nonneg _) (Real.exp_pos _).le
  | succ n ih =>
    rw [raw_succ,Nat.factorial_succ,Nat.cast_mul,mul_comm (_ : ℂ) (n.factorial : ℂ),
      mul_assoc, ← packet_rec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hex := Real.add_one_le_exp d
    refine (norm_sum_le_of_le _ (n := fun _ => Real.exp (e + 2*d + (d+a) + n * (4*d)))
      ?_).trans ?_
    · intro i _
      refine ih (by omega) _ _ _ (fun y hy => ?_) (degree_lower i hr) (fun m => ?_)
      · have sub : ball y (Real.exp (-(d:ℝ))) ⊆ ball x ((n.succ+1 : ℝ)*Real.exp (-d)) :=
          ball_subset_ball' (by rw [Nat.cast_succ]; linarith [mem_ball.mp hy])
        exact ⟨(he y (sub (mem_ball_self (Real.exp_pos _)))).1,
          bound_delta P U hw s q hv f c e (fun z hz => he z (sub hz)) i⟩
      · by_cases hz : coeff m (lower n.succ i r) = 0
        · simp [hz,Real.exp_nonneg]
        obtain ⟨-,k,hk,t,eq⟩ := coeff_lower i hr hz
        rw [eq,norm_mul,Complex.norm_natCast,Real.exp_add]
        gcongr
        · exact (Nat.cast_le.mpr (hk.trans hn)).trans (by linarith)
        · exact ha _
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_option,
        Nat.cast_add,Nat.cast_one,Nat.cast_succ]
      refine (mul_le_mul_of_nonneg_right ((add_le_add_left (Nat.cast_le.mpr hd) _).trans hex)
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      apply le_of_eq
      congr 1
      ring

omit hv hd hw

structure ArchStage (δ : ℝ) (d : ℕ) : Prop where
  size : Fintype.card ι ≤ d
  dir (i) : 2 * ‖PeakDrive.dir P i‖ ≤ Real.exp d
  radius : (d+1 : ℝ)*Real.exp (-(d:ℝ)) ≤ δ

omit [AGp.ExpTheory] [NumberField K] in
lemma eventual_archStage {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ArchStage P δ d := by
  have h : ∀ᶠ d : ℕ in atTop, ∀ i, 2*‖dir P i‖ ≤ Real.exp d :=
    eventually_all.mpr fun _ =>
      (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hh := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)
  simp only [pow_one,pow_zero,← add_mul,add_zero] at hh
  filter_upwards [eventually_ge_atTop (Fintype.card ι), h,
    (hh.comp tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds hδ)]
    with d h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩

include hw

lemma near_packet {δ} (hd : ArchStage P δ d)
    {x} (f : MvPolynomial U.I ℂ) (c : A → ℂ) (e : ℝ)
    (he : ∀ z ∈ ball x δ, z ∈ domain P U ∧
      ‖eval (coord P U z) f - ∑ i ∈ s, c i * wave (q i) z‖ ≤ Real.exp e)
    {r : MvPolynomial ι ℂ} (hr : r.totalDegree ≤ d)
    (ha : ∀ m, ‖coeff m r‖ ≤ Real.exp ((d:ℝ)^2)) :
    ‖jet (tableC P U) (coord P U x) d r f - packet s q W x c r‖ ≤ Real.exp (e + 5*d^2) := by
  have h := near_packet_raw P U hw s q hd.size hd.dir le_rfl f c e
    (fun z hz => he z (ball_subset_ball hd.radius hz)) hr ha
  have h1 : 1 ≤ ‖(d.factorial : ℂ)‖ := by
    rw [Complex.norm_natCast]; exact_mod_cast Nat.factorial_pos d
  refine (le_mul_of_one_le_left (norm_nonneg _) h1).trans ?_
  rw [← norm_mul, jet_apply, mul_sub, mul_inv_cancel_left₀ (norm_pos_iff.mp (zero_lt_one.trans_le h1)),
    show e + 5*(d:ℝ)^2 = e + (d:ℝ)^2 + d * (4 * (d:ℝ)) by ring]
  exact h

omit hw [AGp.ExpTheory]

/-- Frequency of a monomial. -/
def freq (m : ι →₀ ℕ) (i : ι) : ℤ := m i

omit [DecidableEq ι] in
lemma eval_phases (x : ι → ℂ) (g : MvPolynomial ι ℂ) :
    eval (phases x) g =
      ∑ m ∈ g.support, coeff m g * wave (fun i => freq m i) x := by
  conv_lhs => rw [g.as_sum,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),
    wave,dotProduct,Finset.mul_sum,Complex.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [phases, ← Complex.exp_nat_mul,freq,Int.cast_natCast, mul_left_comm]

omit [DecidableEq ι] [Fintype ι] in
lemma freq_bound {g : MvPolynomial ι ℂ} {m} (hm : m ∈ g.support) (i : ι) :
    (freq m i).natAbs ≤ g.totalDegree := by
  simpa only [freq, Int.natAbs_natCast] using
    (Finsupp.le_degree i m).trans (degree_le_totalDegree hm)

end OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive

end
end

/-! ## p-adic jet comparison -/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive

open Adapter Jet MvPolynomial Matrix Filter AlgebraicGeometry
open scoped DualNumber

variable {p : ℕ} [Fact p.Prime] (ρ : qbar →+* ℂ_[p])
variable {ι : Type} [Fintype ι]
    {G H : AGp (Sp qbar)}
    (d : Module.Basis ι qbar G.ratLie)
    (e : Module.Basis ι qbar H.ratLie)
    (U : AChart G.alg.π)
    (V : AChart H.alg.π)
    (T : Matrix ι ι ℂ_[p])
    (x : G.ratPt) (y : H.ratPt)
variable {A : Type} [NormedCommRing A]

/-! Use the sup norm on dual numbers. -/

local instance maxNorm [IsUltrametricDist A] : NormedCommRing A[ε] where
  __ : CommRing A[ε] := inferInstance
  __ : NormedAddCommGroup A[ε] := inferInstanceAs (NormedAddCommGroup (A × A))
  norm_mul_le a b := by
    change max ‖a.fst*b.fst‖ ‖a.fst*b.snd+a.snd*b.fst‖ ≤
      max ‖a.fst‖ ‖a.snd‖ * max ‖b.fst‖ ‖b.snd‖
    refine max_le ((norm_mul_le ..).trans ?_) ((IsUltrametricDist.norm_add_le_max ..).trans
      (max_le ((norm_mul_le ..).trans ?_) ((norm_mul_le ..).trans ?_)))
    all_goals gcongr <;> simp

variable [NormedAlgebra ℂ_[p] A]

local instance maxAlgebra [IsUltrametricDist A] : NormedAlgebra ℂ_[p] A[ε] where
  norm_smul_le r x := norm_smul_le r (show A × A from x)

local instance maxUltra [IsUltrametricDist A] : IsUltrametricDist A[ε] where
  dist_triangle_max x y z := by
    change max (dist x.fst z.fst) (dist x.snd z.snd) ≤
      max (max (dist x.fst y.fst) (dist x.snd y.snd)) (max (dist y.fst z.fst) (dist y.snd z.snd))
    exact max_le
      ((dist_triangle_max _ y.fst _).trans (max_le_max (le_max_left ..) (le_max_left ..)))
      ((dist_triangle_max _ y.snd _).trans (max_le_max (le_max_right ..) (le_max_right ..)))

local instance dualFinite [FiniteDimensional ℂ_[p] A] : FiniteDimensional ℂ_[p] A[ε] :=
  inferInstanceAs (FiniteDimensional ℂ_[p] (A × A))

local instance maxOne [IsUltrametricDist A] [NormOneClass A] : NormOneClass A[ε] where
  norm_one := by change max ‖(1 : A)‖ ‖(0 : A)‖ = _; simp

variable [IsLocalRing A]

variable {J : Type} [Fintype J]
    (g : J → ℂ_[p][ε] →ₐ[ℂ_[p]] A)

private def extra : Option J → ℂ_[p][ε] →ₐ[ℂ_[p]] A[ε]
  | some j => (IsScalarTower.toAlgHom _ _ _).comp (g j)
  | none =>
    { DualNumber.mapCoeff (algebraMap ℂ_[p] A) with
      commutes' := by intro a; ext <;> simp <;> rfl }

private lemma map_direction (w : ι → ℂ_[p]) :
    G.lieMap (algebraMap ℂ_[p] A) (s' := base ρ A) rfl (direction ρ d w) =
      ∑ i, algebraMap ℂ_[p] A (w i) • AGp.extendBasis (base ρ A) d i := by
  simp [direction, Module.Basis.equivFun_symm_apply, map_smulₛₗ]

private lemma lift_extra (v : Option J → ι → ℂ_[p]) :
    (lift ρ d x (extra g) v).val =
      (G.liftDual _ (lift ρ d x g (v ∘ some)) +
        (∑ i, algebraMap ℂ_[p] A (v none i) • AGp.extendBasis (base ρ A) d i).dualPt).val := by
  have h : (base ρ A[ε]).map (.id _) = AGp.thick (base ρ A) := by
    rw [Scheme.pt.map_id,base,AGp.thick,base,Scheme.pt.map_map]
    rfl
  rw [← map_direction, AGp.dualPt_lieMap]
  conv_lhs => rw [← Scheme.pt.map_id (lift _ _ _ _ _).val, ← AGp.val_map (h := h)]
  simp only [lift,Fintype.sum_option,AGp.liftDual,map_add,map_sum,AGp.map_ratMap,AGp.map_map]
  rw [add_comm _ (∑ _, _),← add_assoc]
  rfl

private def dualRed (π : A →ₐ[ℂ_[p]] ℂ_[p]) : A[ε] →ₐ[ℂ_[p]] ℂ_[p] :=
  π.comp (TrivSqZeroExt.fstHom _ _ _)

omit [IsLocalRing A] in
local instance dualRedLocal (π : A →ₐ[ℂ_[p]] ℂ_[p]) [IsLocalHom π] :
    IsLocalHom (dualRed π) where
  map_nonunit _ h := (isUnit_map_iff (DualNumber.red A) _).mp ((isUnit_map_iff π _).mp h)

open scoped MvPolynomialNorm

/-- Availability of a small scalar at a degree scale. -/
public def PadicStage (D : ℕ) : Prop :=
  ∃ s : ℂ_[p], Real.exp (-(D:ℝ)) ≤ ‖s‖ ∧
    ∀ i j, ‖s‖ * ‖mapTable ρ (chartTable V e) i j‖ ≤ 1

open scoped Topology

public lemma eventual_padicStage :
    ∀ᶠ D in atTop, PadicStage ρ e V D := by
  have h : ∀ᶠ s : ℂ_[p] in 𝓝[≠] 0, ∀ i j, ‖s‖ * ‖mapTable ρ (chartTable V e) i j‖ ≤ 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((continuous_norm.continuousAt.mul_const _).mono_left nhdsWithin_le_nhds).eventually
        (ge_mem_nhds (by simp))
  obtain ⟨s, hb, hs⟩ := (h.and (show ∀ᶠ s : ℂ_[p] in 𝓝[≠] 0, s ≠ 0 from self_mem_nhdsWithin)).exists
  filter_upwards [(Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
    (ge_mem_nhds (norm_pos_iff.mpr (show s ≠ 0 from hs)))] with D hD
  exact ⟨s,hD,hb⟩

local notation "DL" => mapTable ρ (chartTable U d)
local notation "DR" => mapTable ρ (chartTable V e)

omit [IsLocalRing A] in
private lemma base_ok : (algebraMap ℂ_[p] A).comp ρ = (base ρ A).toRingHom := by
  simp [base]

variable {D : ℕ} (hd : PadicStage ρ e V D)
  (hx : x.val.support ∈ U.U) (hy : y.val.support ∈ V.U)
  {f : MvPolynomial U.I ℂ_[p]} {k : MvPolynomial V.I ℂ_[p]}
  {a : ℝ} (h : Approx ρ U V d e T x y f k (Real.exp a))

include hd hx hy h

private lemma approx_step (i : Option ι) :
    Approx ρ U V d e T x y (turnedAct DL T i f) (act DR i k) (Real.exp (D+a)) := by
  intro A _ _ _ _ _ _ π _ J _ g v
  dsimp only
  intro hm
  cases i with
  | none =>
    rw [turnedAct_none,act_none]
    exact (h π g v hm).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (by positivity)))
  | some i =>
    classical
    obtain ⟨s,hs,hb⟩ := hd
    let v' : Option J → ι → ℂ_[p] := (Option.elim · (Pi.single i s) v)
    have mx : (lift ρ d x g (fun j => Tᵀ *ᵥ v j)).val.support ∈ U.U := by
      rwa [support_lift _ _ _ _ _ π]
    have my : (lift ρ e y g v).val.support ∈ V.U := by
      rwa [support_lift _ _ _ _ _ π]
    have he := h (dualRed π) (extra g) v'
    dsimp only at he
    rw [lift_extra,lift_extra] at he
    simp only [Function.comp_def,v',Option.elim] at he
    rw [aeval_shift _ _ _ (base_ok ρ) _ mx,
        aeval_shift _ _ _ (base_ok ρ) _ my] at he
    specialize he (fun j => by
      rw [ev_shift _ _ _ (base_ok ρ) _ my]
      refine max_le (hm j) ?_
      dsimp only
      simp only [Pi.single_apply,ite_smul,zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, map_smul, norm_smul]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hb i j)
      exact norm_eval₂Hom_le (fun a => by rw [norm_algebraMap,norm_one,mul_one]) hm _)
    have law : ∑ j, (Tᵀ *ᵥ Pi.single i s) j • diff DL j f =
        s • turnedAct DL T (some i) f := by
      rw [mulVec_single, turnedAct_some,Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul,mul_comm s]; rfl
    rw [law] at he
    have ht := (le_max_right ..).trans he
    simp only [Pi.single_apply,ite_smul,zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      map_smul] at ht
    rw [act_some]
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-(D:ℝ)))
    rw [← Real.exp_add,neg_add_cancel_left]
    refine (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans ?_
    rw [← norm_smul,smul_sub]
    exact ht

variable (hb : ∀ i, ‖ρ (V.ev y.val i)‖ ≤ 1)
include hb

omit hd hx hy in
private lemma approx_base :
    ‖eval (ρ ∘ U.ev x.val) f - eval (ρ ∘ V.ev y.val) k‖ ≤ Real.exp a := by
  have l := h (AlgHom.id _ _) (J := Empty) (fun i => i.elim) (fun i => i.elim)
  simp only [lift, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    AGp.val_ratMap, ← base_ok, Algebra.algebraMap_self, RingHom.id_comp] at l
  rw [show ρ ∘ U.ev x.val = U.ev (x.val.map ρ) from funext fun i => (U.ev_map ..).symm,
    show ρ ∘ V.ev y.val = V.ev (y.val.map ρ) from funext fun i => (V.ev_map ..).symm]
  exact l (fun i => by rw [V.ev_map]; exact hb _)

private lemma approx_raw
    {n : ℕ} {r : MvPolynomial ι ℂ_[p]} (hr : r.totalDegree ≤ n)
    (hc : ∀ m, ‖coeff m r‖ ≤ 1) :
    ‖raw DL (ρ ∘ U.ev x.val) n (turn T r) f -
      raw DR (ρ ∘ V.ev y.val) n r k‖ ≤ Real.exp (n*D+a) := by
  induction n generalizing r f k a with
  | zero =>
    rw [raw_zero,raw_zero,eval_zero_turn,← mul_sub,norm_mul,Nat.cast_zero,zero_mul,zero_add]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (approx_base ρ d e U V T x y h hb)
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hr),eval_C]
    exact hc 0
  | succ n ih =>
    rw [raw_turn_succ,raw_succ,← Finset.sum_sub_distrib,Nat.cast_succ,add_mul,one_mul,add_assoc]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le
      (fun i _ => ih (approx_step ρ d e U V T x y hd hx hy h i) (degree_lower i hr) ?_)
    intro m
    by_cases hz : coeff m (lower (n+1) i r) = 0
    · simp [hz]
    obtain ⟨-,w,-,b,eq⟩ := coeff_lower i hr hz
    rw [eq,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (hc _)

/-- Transfer jet requests through pullback, accurate up to a
cost of twice the degree cutoff squared in log scale. -/
public lemma near_jet
    {r : MvPolynomial ι ℂ_[p]} (hr : r.totalDegree ≤ D)
    (hc : ∀ m, ‖coeff m r‖ ≤ 1) :
    ‖jet DL (ρ ∘ U.ev x.val) D (turn T r) f -
      jet DR (ρ ∘ V.ev y.val) D r k‖ ≤ Real.exp (a + 2*D^2) := by
  rw [jet_apply,jet_apply,← mul_sub,norm_mul,norm_inv,
    show a + 2*D^2 = (D:ℝ)^2 + (D*D+a) by ring,Real.exp_add]
  exact mul_le_mul
    ((PadicComplex.LogTheory.inv_norm_natCast_le p ℂ_[p] _).trans (factorial_le_exp_sq D))
    (approx_raw ρ d e U V T x y hd hx hy h hb hr hc)
    (norm_nonneg _) (Real.exp_pos _).le

end OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive
