module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Denominators
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Calibration
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PureLinear
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import OAI.NumberTheory.Transcendence.Exponential.ME.QOver

/-!
# Fiber charts for the simplicity argument

We will work with projective j coordinates and the Eichler integrals;
using cusp charts as in Detection we set up the compact-fiber argument.
-/

noncomputable section

open ModularForm UpperHalfPlane Function.Periodic Metric Filter Topology
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Rigidity

/-! ### Projective coordinate -/


def formsD : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
def formsE : ModularForm 𝒮ℒ 12 := E₄.pow 3

section

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular
variable {w : ℕ} (hw : 0 < w)

def J (w : ℕ) (x : ℂ) : ℂ × ℂ :=
  (UpperHalfPlane.cuspFunction w formsD x, UpperHalfPlane.cuspFunction w formsE x)

theorem constD : (qExpansion 1 formsD).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

theorem constE : (qExpansion 1 formsE).constantCoeff = 1 := by
  change PowerSeries.constantCoeff (qExpansion 1 (E₄.pow 3)) = _
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, qexp_E4]
  simp [Exponential.ME.eisCoeff]

theorem period (w : ℕ) : (w : ℝ) ∈ (𝒮ℒ).strictPeriods := by
  simpa using nsmul_mem (one_mem_strictPeriods_SL) w

variable (f : ModularForm 𝒮ℒ 12)

theorem qtail : taylorSeries 0 (UpperHalfPlane.cuspFunction (1 : ℕ) f) = qExpansion 1 f := by
  ext
  rw [coeff_taylorSeries, qExpansion_coeff, Nat.cast_one, div_eq_inv_mul]

include hw

theorem analytic : AnalyticOnNhd ℂ (UpperHalfPlane.cuspFunction w f) (ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  exact fun z hz => (ModularFormClass.differentiableAt_cuspFunction f (Nat.cast_pos.mpr hw)
    (period _) (mem_ball_zero_iff.mp hz)).differentiableWithinAt

theorem center : UpperHalfPlane.cuspFunction w f 0 = (qExpansion 1 f).constantCoeff := by
  have h (n : ℕ) (hn : 0 < n) :=
    UpperHalfPlane.cuspFunction_apply_zero (Nat.cast_pos.mpr hn)
      (analytic hn f 0 (mem_ball_self one_pos))
      (SlashInvariantFormClass.periodic_comp_ofComplex f (period _))
  rw [← qtail, constantCoeff_taylorSeries, h w hw, h 1 one_pos]

theorem J_zero : J w 0 = (0, 1) := by rw [J, center hw, center hw, constD, constE]

theorem J_q (z : ℍ) : J w (qParam w z) = (formsD z, formsE z) := by
  simp only [J, SlashInvariantFormClass.eq_cuspFunction _ _ (period w) (Nat.cast_pos.mpr hw).ne']

theorem J_ne {x : ℂ} (hx : x ∈ ball 0 1) : J w x ≠ 0 := by
  rcases eq_or_ne x 0 with rfl|h
  · rw [J_zero hw]
    exact fun h => one_ne_zero (congrArg Prod.snd h)
  obtain ⟨z, rfl⟩ := q_surj (Nat.cast_pos.mpr hw) hx h
  rw [J_q hw]
  exact fun h => discriminant_ne_zero z (congrArg Prod.fst h)

theorem J_match {v : ℕ} (hv : 0 < v) {s γ δ : SL(2, ℤ)} {x y : ℂ}
    (h : ChartMatch s γ w x δ v y) : ∃ c : ℂ, J w x = c • J v y := by
  rcases h with ⟨_, rfl, rfl⟩|⟨z,t,h,rfl,rfl⟩
  · exact ⟨1, by rw [one_smul, J_zero hw, J_zero hv]⟩
  rw [J_q hw, J_q hv]
  let b := Matrix.SpecialLinearGroup.mapGL ℝ (γ⁻¹ * (s * δ))
  have hz : z = b • t := by
    change z = (γ⁻¹ * (s * δ)) • t
    rw [mul_smul, mul_smul, ← h, inv_smul_smul]
  rw [hz, SlashInvariantForm.slash_action_eqn' _ (show b ∈ 𝒮ℒ from ⟨_,rfl⟩),
    SlashInvariantForm.slash_action_eqn' _ (show b ∈ 𝒮ℒ from ⟨_,rfl⟩)]
  exact ⟨_, rfl⟩

end

open Denominators PowerSeries

def ratio (x : ℂ) := (J 1 x).1 / (J 1 x).2

theorem atD : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (1 : ℕ) formsD) 0 :=
  analytic (w := 1) one_pos formsD 0 (mem_ball_self one_pos)
theorem atE : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (1 : ℕ) formsE) 0 :=
  analytic (w := 1) one_pos formsE 0 (mem_ball_self one_pos)
theorem neE : UpperHalfPlane.cuspFunction (1 : ℕ) formsE 0 ≠ 0 := by
  rw [center one_pos, constE]; exact one_ne_zero

theorem at_ratio : AnalyticAt ℂ ratio 0 := atD.div atE neE

theorem ratio_series : qExpansion 1 formsE * taylorSeries 0 ratio = qExpansion 1 formsD := by
  rw [← qtail, ← qtail, ← taylorSeries_fun_mul atE at_ratio]
  exact taylorSeries_congr ((atE.continuousAt.eventually_ne neE).mono fun x hx => mul_div_cancel₀ _ hx)

open Exponential.ME.Modular in
theorem integral_ratio (R : Subring ℂ) : taylorSeries 0 ratio ∈ series R := by
  refine of_mul_mem constE ((QOver.iff_coeff formsE).mp ((QOver.eisen4 R).pow 3)) ?_
  rw [ratio_series]
  exact (QOver.iff_coeff formsD).mp (QOver.discr R)

theorem finite_ratio {p : ℂ → ℂ} (hp : AnalyticAt ℂ p 0) (h0 : p 0 = 0)
    (hr : taylorSeries 0 p ∈ series rationals) {n : ℕ} {a : Fin n → Fin n → ℂ} (ha : a ≠ 0)
    (he : ∀ᶠ z in 𝓝 0, ∑ i, ∑ j, a i j * ratio z ^ i.val * ratio (p z) ^ j.val = 0) :
    HasFinitePrimes (taylorSeries 0 p) := by
  have r0 : (taylorSeries 0 ratio).constantCoeff = 0 := by
    rw [constantCoeff_taylorSeries, ratio, J_zero one_pos]; simp
  refine of_relation r0 ?_ (.of_forall fun _ => integral_ratio _) hr (by simpa) ha ?_
  · have h1 : (qExpansion 1 formsD).coeff 1 = 1 := discriminant_qExpansion_coeff_one
    rwa [← ratio_series, coeff_one_mul, r0, constE, mul_zero, mul_one, zero_add] at h1
  rw [← taylorSeries_comp_zero at_ratio hp h0]
  have hc : AnalyticAt ℂ (ratio ∘ p) 0 := .comp (by rw [h0]; exact at_ratio) hp
  let f (i j : Fin n) (z : ℂ) := a i j * ratio z ^ i.val * (ratio ∘ p) z ^ j.val
  have hl (i j : Fin n) := (analyticAt_const (v := a i j)).fun_mul
    (at_ratio.fun_pow i.val)
  have hf (i j : Fin n) : AnalyticAt ℂ (f i j) 0 := (hl i j).mul (hc.pow j.val)
  have hz : taylorSeries 0 (fun z => ∑ i, ∑ j, f i j z) = taylorSeries 0 0 := taylorSeries_congr he
  rw [taylorSeries_fun_sum (fun i _ => Finset.analyticAt_fun_sum _ fun j _ => hf i j),
    taylorSeries_zero] at hz
  rw [← hz]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [taylorSeries_fun_sum (fun j _ => hf i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [taylorSeries_fun_mul (hl i j) (hc.fun_pow _), taylorSeries_const_mul,
    taylorSeries_fun_pow at_ratio, taylorSeries_fun_pow hc]

/-! ### Discreteness -/

open CongruenceSubgroup

variable {O O' : Orbit}

structure Grids (O : Orbit) where
  grid : ℕ → AddSubgroup (O → ℂ)
  discrete (n) : DiscreteTopology (grid n)
  fills {y} : y ∈ O.lattice → ∀ᶠ n in atTop, y ∈ grid n

theorem grids (h : O.IsQForm) : Nonempty (Grids O) := by
  obtain ⟨e, he⟩ := h
  let ℤ' := (Int.castAddHom ℝ).range
  let grid (n : ℕ) : AddSubgroup (O → ℂ) := {
    carrier := {y | ∀ i, (n.factorial : ℝ) * e.symm y i ∈ ℤ'}
    zero_mem' := fun i => by simp
    add_mem' := fun hx hy i => by
      rw [map_add, Pi.add_apply, mul_add]; exact ℤ'.add_mem (hx _) (hy _)
    neg_mem' := fun hx i => by rw [map_neg, Pi.neg_apply, mul_neg]; exact ℤ'.neg_mem (hx _) }
  refine ⟨grid, fun n => discreteTopology_of_isOpen_singleton_zero ?_, ?_⟩
  · have c : Continuous fun x : grid n => (n.factorial : ℝ) • e.symm x :=
      (continuous_const (y := (n.factorial : ℝ))).smul (e.symm.toContinuousLinearEquiv.continuous.comp continuous_subtype_val)
    rw [isOpen_iff_mem_nhds]
    rintro _ rfl
    filter_upwards [c.norm.continuousAt.eventually (gt_mem_nhds (a := 1) (by simp))] with x hx
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    apply e.symm.injective
    rw [ZeroMemClass.coe_zero, map_zero]
    ext i
    obtain ⟨z,hz⟩ := x.property i
    change (z : ℝ) = _ at hz
    have hlt : |(z : ℝ)| < 1 := by
      rw [hz, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ i).trans_lt hx
    have : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
    exact (mul_eq_zero.mp (hz.symm.trans (by rw [this, Int.cast_zero]))).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')
  · intro y hy
    change y ∈ (O.lattice : Set _) at hy
    rw [he] at hy
    obtain ⟨a,rfl⟩ := hy
    change ∀ᶠ n : ℕ in atTop, ∀ i, (n.factorial : ℝ) * e.symm (e _) i ∈ ℤ'
    simp only [LinearEquiv.symm_apply_apply]
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop (a i).den] with n hn
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (a i).den_pos hn
    refine ⟨(a i).num * k, ?_⟩
    change ((_ : ℤ) : ℝ) = _
    rw [Int.cast_mul, Int.cast_natCast, hk, Nat.cast_mul, Rat.cast_def, ← mul_div_assoc,
      eq_div_iff (Nat.cast_ne_zero.mpr (a i).den_pos.ne')]
    ring

theorem eventually_fg {G A : Type} [Group G] [Group.FG G] [AddCommGroup A]
    (g : ℕ → AddSubgroup A) (f : G → A) (mul : ∀ x y, f (x*y) = f x + f y)
    (hf : ∀ x, ∀ᶠ n in atTop, f x ∈ g n) : ∀ᶠ n in atTop, ∀ x, f x ∈ g n := by
  obtain ⟨S,hS,fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  have step : ∀ᶠ n in atTop, ∀ s ∈ S, f s ∈ g n :=
    (eventually_all_finite fin).mpr fun s _ => hf s
  filter_upwards [step] with n hn s
  have h1 : f 1 = 0 := by simpa using (mul 1 1).symm
  refine Subgroup.closure_induction (p := fun s _ => f s ∈ g n) hn ?_ ?_ ?_
    (show s ∈ Subgroup.closure S from by rw [hS]; trivial)
  · simp [h1]
  · intro x y _ _ hx hy
    rw [mul]
    exact add_mem hx hy
  · intro x _ hx
    have e := mul x (x⁻¹)
    rw [mul_inv_cancel, h1] at e
    rw [eq_neg_of_add_eq_zero_right e.symm]
    exact neg_mem hx

theorem Grids.stable (g : Grids O) (d : (O' → ℂ) →ₗ[ℂ] (O → ℂ))
    (h : ∀ x ∈ O'.lattice, d x ∈ O.lattice) :
    ∀ᶠ n in atTop, ∀ s ∈ Gamma1 O'.level, d (O'.vector s) ∈ g.grid n := by
  have : Group.FG SL(2, ℤ) := Group.fg_iff.mpr
    ⟨_, SpecialLinearGroup.SL2Z_generators, Set.toFinite _⟩
  refine (eventually_fg g.grid (fun s : Gamma1 O'.level => d (O'.vector s)) ?_ ?_).mono
    fun _ hn s hs => hn ⟨s,hs⟩
  · intro x y; rw [Subgroup.coe_mul, O'.vector_mul x.property, map_add]
  · intro x; exact g.fills (h _ (O'.vector_mem _ x.property))

/-! ### Charts -/

variable (O O')

abbrev Ch := Option SL(2, ℤ)
def w : Ch → ℕ := fun x => Option.elim x 1 (fun _ => O.level)

theorem wpos (c) : 0 < w O c := by
  cases c
  · exact one_pos
  · exact NeZero.pos O.level

def branch (c : Ch) (x : ℂ) (f : O) : ℂ :=
  eBranch f.val (c.getD 1) (w O c) x

theorem width (c : Ch) (f : O) :
    WidthOk ((f.val : ℍ → ℂ) ∣[(2 : ℤ)] (c.getD 1)) (w O c) := by
  cases c with
  | none =>
    simp only [Option.getD_none, SlashAction.slash_one]
    exact f.val.width
  | some c =>
    change WidthOk _ O.level
    rw [← Orbit.level_eq f]
    exact chart_width f.val.global ((invAt _).mono (gamma_le_gamma1 _)) (NeZero.pos _) c

theorem an_branch (c : Ch) :
    AnalyticOnNhd ℂ (branch O c) (ball 0 1) :=
  fun x hx => .pi fun f => branch_analytic (width O c f) x hx

@[expose] public def prim (x : ℂ) (f : O) : ℂ := diskPrim 1 f.val x

theorem branch_main : branch O none = prim O := by
  ext
  rw [branch, eBranch, Option.getD_none, SlashAction.slash_one, symbol_one, add_zero]
  rfl

def j (c : Ch) := J (w O c)

theorem an_j (c : Ch) : AnalyticOnNhd ℂ (j O c) (ball 0 1) :=
  fun x hx => (analytic (wpos O c) formsD x hx).prod (analytic (wpos O c) formsE x hx)

theorem red :
    ∃ (r : ℝ) (S : Set Ch), 0 < r ∧ r < 1 ∧ S.Finite ∧ ∀ (c : Ch), ∀ x ∈ ball 0 1,
      ∃ d ∈ S, ∃ y ∈ closedBall 0 r, ∃ s ∈ Gamma1 O.level,
        branch O c x - branch O d y = O.vector s ∧
          ∃ a : ℂ, j O c x = a • j O d y := by
  obtain ⟨r,hr,hr',S,hS,h⟩ := chart_reduction (Gamma1 O.level) (NeZero.pos O.level)
  refine ⟨r, _, hr, hr', hS.image some, fun c x hx => ?_⟩
  obtain ⟨d,hd,y,hy,s,hs,he⟩ := h (c.getD 1) _ _ (wpos O c) hx
  refine ⟨_, ⟨d,hd,rfl⟩, y, hy, s, hs, ?_, J_match (wpos O c) (wpos O _) he⟩
  rw [sub_eq_iff_eq_add']
  exact funext fun f => branch_change f.val.global (invAt _) (by rwa [Orbit.level_eq])
    (width O c f) (width O (some d) f) he

/-! ### Fiber construction -/

public abbrev Vec (O : Orbit) := O → ℂ
public abbrev Pair (O : Orbit) := Vec O × ℂ
abbrev Index (O : Orbit) := (O → Ch) × Ch

variable {O O'}
variable (d : O → Vec O →ₗ[ℂ] Vec O) (A : Vec O' →ₗ[ℂ] Vec O)

def family (c : Index O) (x : Pair O) :=
  (∑ i, d i (branch O (c.1 i) (x.1 i))) - A (branch O' c.2 x.2)

public theorem an_coord {x : Pair O} (i : O) : AnalyticAt ℂ (fun y => y.1 i) x :=
  (analyticAt_pi_iff (f := fun i (y : Pair O) => y.1 i)).mp analyticAt_fst i

theorem in1 {x : Pair O} (hx : x ∈ ball 0 1) (i) : x.1 i ∈ ball 0 1 :=
  mem_ball_zero_iff.mpr ((norm_le_pi_norm _ _).trans_lt ((show ‖x.1‖ ≤ ‖x‖ from le_max_left _ _).trans_lt
    (mem_ball_zero_iff.mp hx)))

theorem in2 {x : Pair O} (hx : x ∈ ball 0 1) : x.2 ∈ ball 0 1 :=
  mem_ball_zero_iff.mpr ((show ‖x.2‖ ≤ ‖x‖ from le_max_right _ _).trans_lt (mem_ball_zero_iff.mp hx))

theorem an_family (c : Index O) : AnalyticOnNhd ℂ (family d A c) (ball 0 1) := by
  intro x hx
  unfold family
  apply AnalyticAt.sub
  · apply Finset.analyticAt_fun_sum
    intro i _
    exact ((d i).toContinuousLinearMap.analyticAt _).comp
      ((an_branch O _ _ (in1 hx i)).comp_of_eq (an_coord (x := x) i) rfl)
  · exact (A.toContinuousLinearMap.analyticAt _).comp
      ((an_branch O' _ _ (in2 hx)).comp analyticAt_snd)

def u (O' : Orbit) (c : Index O) (x : Pair O) := j O' c.2 x.2
def v (i : O) (c : Index O) (x : Pair O) := j O (c.1 i) (x.1 i)

theorem charts (q : O.IsQForm)
    (hd : ∀ i x, x ∈ O.lattice → d i x ∈ O.lattice)
    (hA : ∀ x, x ∈ O'.lattice → A x ∈ O.lattice)
    (i : O) :
    ∃ C : FiberCharts (Vec O) (Index O), C.f = family d A ∧ C.u = u O' ∧ C.v = v i := by
  obtain ⟨g⟩ := grids q
  obtain ⟨n, dn, An⟩ := ((eventually_all.mpr fun t => g.stable (d t) (hd t)).and
    (g.stable A hA)).exists
  have := g.discrete n
  refine ⟨{
    f := family d A
    u := u O'
    v := v i
    periods := g.grid n
    periods_closed := AddSubgroup.isClosed_of_discreteTopology
    periods_discrete := this
    analytic_f := an_family d A
    analytic_u := fun c x hx => (an_j O' _ _ (in2 hx)).comp analyticAt_snd
    analytic_v := fun c x hx => (an_j O _ _ (in1 hx i)).comp_of_eq (an_coord (x := x) i) rfl
    u_ne_zero := fun c x hx => J_ne (wpos O' _) (in2 hx)
    v_ne_zero := fun c x hx => J_ne (wpos O _) (in1 hx i)
    reduces := ?_ }, rfl,rfl,rfl⟩
  obtain ⟨r,S,pr,hr,fin,h⟩ := red O
  obtain ⟨r',S',_,hr',fin',h'⟩ := red O'
  have fS : (({c : O → Ch | ∀ t, c t ∈ S}) ×ˢ S').Finite :=
    (Set.Finite.pi' (fun _ => fin)).prod fin'
  refine ⟨fS.toFinset, max r r', max_lt hr hr', fun c x hx => ?_⟩
  choose b hb y hy s hs he hj using fun t => h (c.1 t) _ (in1 hx t)
  obtain ⟨b',hb',y',hy',s',hs',he',hj'⟩ := h' c.2 _ (in2 hx)
  refine ⟨(b,b'), fS.mem_toFinset.mpr ⟨hb,hb'⟩, (y,y'), ?_, ?_, hj', hj i⟩
  · rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le_max ((pi_norm_le_iff_of_nonneg pr.le).mpr fun t =>
      mem_closedBall_zero_iff.mp (hy t)) (mem_closedBall_zero_iff.mp hy')
  · unfold family
    dsimp
    rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← map_sub, he']
    apply sub_mem _ (An _ hs')
    refine sum_mem fun t _ => ?_
    rw [← map_sub, he t]
    exact dn _ _ (hs t)

/-- Left side of the equation of Eichler primitives. -/
@[expose] public def lhs (d : O → Vec O →ₗ[ℂ] Vec O) (x : Vec O) :=
  ∑ i, d i (prim O (x i))

public theorem finite_fiber (hFiber : FiberRelation) (q : O.IsQForm)
    (hd : ∀ i x, x ∈ O.lattice → d i x ∈ O.lattice)
    (hA : ∀ x, x ∈ O'.lattice → A x ∈ O.lattice)
    (p : Pair O → Vec O) (hp : AnalyticAt ℂ p 0) (h0 : p 0 = 0)
    (he : ∀ᶠ t in 𝓝 0, lhs d (p t) = t.1 + A (prim O' t.2))
    (i : O) (hi : taylorSeries 0 (fun z => p (0,z) i) ∈ series rationals) :
    HasFinitePrimes (taylorSeries 0 (fun z => p (0,z) i)) := by
  obtain ⟨C,hf,hu,hv⟩ := charts d A q hd hA i
  let c : Index O := (fun _ => none, none)
  have hf' : ∀ᶠ t in 𝓝 0, C.f c (p t, t.2) = t.1 := by
    rw [hf]
    simp only [family,c,branch_main,sub_eq_iff_eq_add]
    exact he
  have hJ : (J 1 0).2 ≠ 0 := by rw [J_zero one_pos]; exact one_ne_zero
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.val_injective.countable
  obtain ⟨n,a,ha,hh⟩ := hFiber _ _ C c (fun t => (p t, t.2)) (by rw [h0]; rfl)
    (hp.prod analyticAt_snd) hf' (by rw [hu]; exact hJ) (by rw [hv]; exact hJ)
  rw [hu,hv] at hh
  have hn : AnalyticAt ℂ (fun z => p (0,z)) 0 :=
    hp.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  exact finite_ratio ((analyticAt_pi_iff (f := fun i z => p (0,z) i)).mp hn i)
    (congrFun h0 i) hi ha hh

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Rigidity
