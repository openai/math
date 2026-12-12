module

public import OAI.NumberTheory.Transcendence.Exponential.Fields.BetaAlgebraicity
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian
import Mathlib.Analysis.Complex.IsIntegral

/-!
# Taylor conjugation via a local addition law

Suppose analytic functions y around 0 over the complexes have algebraic
values and first derivatives at zero, and a rational addition law over
the algebraic numbers. Then acting on the Taylor coefficients of the
argument x(t) of y via a field automorphism acts on those of y(x(t)).
Here x(t) must vanish at the midpoint (where we take Taylor expansions).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Beta

open Complex Set Filter Topology

def mid : ℂ := 1/2
def half : ℝ := 1/2

theorem ofReal_half : (half : ℂ) = mid := by norm_num [half, mid]
theorem mid_reg (b : Bool) : mid ∈ reg b :=
  ofReal_half ▸ real_reg _ (by norm_num [half]) (by norm_num [half])

abbrev Aut := ℂ ≃ₐ[qbar] ℂ

structure Matched (σ : Aut) (n : ℕ) (f g : ℂ → ℂ) : Prop where
  left : AnalyticAt ℂ f mid
  right : AnalyticAt ℂ g mid
  eq : ∀ k ≤ n, σ (iteratedDeriv k f mid) = iteratedDeriv k g mid

variable {σ : Aut} {n : ℕ}

theorem fixed {a : ℂ} (h : a ∈ qbar) : σ a = a := σ.commutes ⟨a, h⟩

namespace Matched

variable {f g f' g' : ℂ → ℂ}

theorem congr (h : Matched σ n f g)
    (e : f =ᶠ[𝓝 mid] f') (e' : g =ᶠ[𝓝 mid] g') : Matched σ n f' g' :=
  ⟨h.left.congr e, h.right.congr e', fun k le => by
    rw [← e.iteratedDeriv_eq, ← e'.iteratedDeriv_eq]; exact h.eq k le⟩

theorem const {a b : ℂ} (e : σ a = b) : Matched σ n (fun _ => a) (fun _ => b) :=
  ⟨analyticAt_const, analyticAt_const, fun _ _ => by simp [iteratedDeriv_const, apply_ite σ, e]⟩

theorem zero (hf : AnalyticAt ℂ f mid) (hg : AnalyticAt ℂ g mid)
    (h0 : σ (f mid) = g mid) : Matched σ 0 f g :=
  ⟨hf, hg, fun k le => by interval_cases k; simpa⟩

theorem val (h : Matched σ n f g) : σ (f mid) = g mid := by simpa using h.eq 0 (by omega)

theorem succ (h : Matched σ 0 f g) (hd : Matched σ n (deriv f) (deriv g)) :
    Matched σ (n+1) f g :=
  ⟨h.left, h.right, fun
    | 0, _ => h.eq 0 le_rfl
    | k+1, le => by rw [iteratedDeriv_succ', iteratedDeriv_succ']; exact hd.eq k (by omega)⟩

theorem var : Matched σ n (fun z => z) (fun z => z) := by
  have h0 : Matched σ 0 (fun z => z) (fun z => z) :=
    .zero analyticAt_id analyticAt_id (by simp [mid, map_ofNat])
  cases n
  · exact h0
  apply h0.succ
  simp only [deriv_id'']
  exact .const (map_one σ)


theorem add (h : Matched σ n f g) (h' : Matched σ n f' g') :
    Matched σ n (fun z => f z + f' z) (fun z => g z + g' z) := by
  refine ⟨h.left.add h'.left, h.right.add h'.right, fun k le => ?_⟩
  rw [iteratedDeriv_fun_add h.left.contDiffAt h'.left.contDiffAt,
      iteratedDeriv_fun_add h.right.contDiffAt h'.right.contDiffAt]
  rw [map_add, h.eq k le, h'.eq k le]

theorem sub (h : Matched σ n f g) (h' : Matched σ n f' g') :
    Matched σ n (fun z => f z - f' z) (fun z => g z - g' z) := by
  refine ⟨h.left.sub h'.left, h.right.sub h'.right, fun k le => ?_⟩
  rw [iteratedDeriv_fun_sub h.left.contDiffAt h'.left.contDiffAt,
      iteratedDeriv_fun_sub h.right.contDiffAt h'.right.contDiffAt]
  rw [map_sub, h.eq k le, h'.eq k le]

theorem mul (h : Matched σ n f g) (h' : Matched σ n f' g') :
    Matched σ n (fun z => f z * f' z) (fun z => g z * g' z) := by
  refine ⟨h.left.mul h'.left, h.right.mul h'.right, fun k le => ?_⟩
  rw [iteratedDeriv_fun_mul h.left.contDiffAt h'.left.contDiffAt,
      iteratedDeriv_fun_mul h.right.contDiffAt h'.right.contDiffAt]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  rw [map_mul, map_mul, map_natCast, h.eq j (by omega), h'.eq _ (by omega)]

theorem pow (h : Matched σ n f g) (k : ℕ) :
    Matched σ n (fun z => f z ^ k) (fun z => g z ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact .const (map_one σ)
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem down (h : Matched σ n f g) {k} (le : k ≤ n) : Matched σ k f g :=
  ⟨h.left, h.right, fun _ lt => h.eq _ (lt.trans le)⟩

theorem derivative (h : Matched σ (n+1) f g) : Matched σ n (deriv f) (deriv g) :=
  ⟨h.left.deriv, h.right.deriv, fun k le => by
    simpa only [iteratedDeriv_succ'] using h.eq (k+1) (by omega)⟩

private theorem di (h : AnalyticAt ℂ f mid) (h0 : f mid ≠ 0) :
    (fun z => (0-deriv f z)*((f z)⁻¹)^2) =ᶠ[𝓝 mid] deriv (fun z => (f z)⁻¹) := by
  filter_upwards [h.eventually_analyticAt, h.continuousAt.eventually_ne h0] with z hz hn
  rw [(hz.differentiableAt.hasDerivAt.fun_inv hn).deriv, zero_sub, div_eq_mul_inv, inv_pow]

theorem inv (h : Matched σ n f g) (h0 : f mid ≠ 0) :
    Matched σ n (fun z => (f z)⁻¹) (fun z => (g z)⁻¹) := by
  have g0 : g mid ≠ 0 := h.val ▸ ((map_ne_zero σ).mpr h0)
  induction n with
  | zero => exact .zero (h.left.fun_inv h0) (h.right.fun_inv g0) (by rw [map_inv₀, h.val])
  | succ n ih =>
    specialize ih (h.down (by omega))
    exact (ih.down (by omega)).succ <|
      (((const (map_zero σ)).sub h.derivative).mul (ih.pow 2)).congr (di h.left h0) (di h.right g0)

theorem div (h : Matched σ n f g) (h' : Matched σ n f' g') (h0 : f' mid ≠ 0) :
    Matched σ n (fun z => f z / f' z) (fun z => g z / g' z) := by
  simpa only [div_eq_mul_inv] using h.mul (h'.inv h0)

theorem sum {ι : Type*} {f g : ℂ → ι → ℂ} (s : Finset ι)
    (h : ∀ i, Matched σ n (fun z => f z i) (fun z => g z i)) :
    Matched σ n (fun z => ∑ i ∈ s, f z i) (fun z => ∑ i ∈ s, g z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const (map_zero σ)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem vanish (h : ∀ n, Matched σ n f g) (hf : ∀ᶠ z in 𝓝 mid, f z = 0) :
    ∀ᶠ z in 𝓝 mid, g z = 0 := by
  rw [← analyticOrderAt_eq_top, ENat.eq_top_iff_forall_ge] at hf ⊢
  intro n
  specialize hf n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (h n).left] at hf
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (h n).right]
  intro i hi
  rw [← (h n).eq i hi.le, hf i hi, map_zero]

theorem T_match : Matched σ n T T := by
  have h : I ∈ qbar := mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic
  exact (var.sub (const (fixed h))).inv
    (sub_ne_zero.mpr fun e => by simpa [mid] using congrArg im e)

theorem relation {m : ℕ} (P : Form m) (h : Matched σ n f g) :
    Matched σ n (fun z => eval (T z) (f z) P) (fun z => eval (T z) (g z) (σ ∘ P)) := by
  simp only [eval, sumLM, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
  apply sum
  intro i
  exact (const rfl).mul ((T_match.pow _).mul (h.pow _))

end Matched

open MvPolynomial

variable {J K : Type*}

theorem matched_aeval (p : MvPolynomial K qbar) {f g : ℂ → K → ℂ}
    (h : ∀ i, Matched σ n (fun z => f z i) (fun z => g z i)) :
    Matched σ n (fun z => aeval (f z) p) (fun z => aeval (g z) p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp only [aeval_C]; exact .const (σ.commutes _)
  | add _ _ hp hq => simpa only [map_add] using hp.add hq
  | mul_X _ i hp => simpa only [map_mul, aeval_X] using hp.mul (h i)

variable [Fintype J] [DecidableEq J] [Fintype K]

private theorem lin (L : (J → ℂ) →L[ℂ] ℂ) (x : J → ℂ) :
    L x = ∑ j, x j * L (Pi.single j 1) := by
  simp_rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [← map_sum, Finset.univ_sum_single]

open PolyImplicit in
private theorem poly_deriv (p : MvPolynomial K qbar)
    {x : ℂ → K → ℂ} {v : K → ℂ} {t : ℂ} (h : HasDerivAt x v t) :
    HasDerivAt (fun z => aeval (x z) p) (∑ i, v i * aeval (x t) (pderiv i p)) t := by
  classical
  have := ((contDiff_aeval (n := 1) p).differentiable one_ne_zero (x t)).hasFDerivAt.comp_hasDerivAt t h
  simpa only [lin _ v, fderiv_aeval_single] using! this

structure Law (y : (J → ℂ) → K → ℂ) where
  analytic : ∀ i, AnalyticAt ℂ (fun z => y z i) 0
  y0 : ∀ i, y 0 i ∈ qbar
  y1 : ∀ i j, fderiv ℂ (fun z => y z i) 0 (Pi.single j 1) ∈ qbar
  P : K → MvPolynomial (K ⊕ K) qbar
  D : MvPolynomial (K ⊕ K) qbar
  add : ∀ᶠ z in 𝓝 0, ∀ᶠ w in 𝓝 0,
    let ev := aeval (R := qbar) (Sum.elim (y z) (y w))
    ev D ≠ 0 ∧ ∀ i, y (z+w) i = ev (P i) / ev D

namespace Law

variable {y : (J → ℂ) → K → ℂ} (L : Law y)

include L

-- The rational expression for the derivative will involve these inputs:
def coords (y : (J → ℂ) → K → ℂ) (x : ℂ → J → ℂ) (t : ℂ) : K ⊕ K → ℂ :=
  Sum.elim (y (x t)) (y 0)

def velocity (y : (J → ℂ) → K → ℂ) (x : ℂ → J → ℂ) (t : ℂ) : K ⊕ K → ℂ :=
  Sum.elim 0 fun i => fderiv ℂ (fun z => y z i) 0 (fun j => deriv (fun z => x z j) t)

def rhs (x : ℂ → J → ℂ) (i : K) (t : ℂ) : ℂ :=
  let ev := aeval (R := qbar) (coords y x t)
  let dv p := ∑ k, velocity y x t k * ev (pderiv k p)
  (dv (L.P i) * ev L.D - ev (L.P i) * dv L.D) / ev L.D ^ 2

theorem ode {x : ℂ → J → ℂ} (h0 : x mid = 0) (ha : AnalyticAt ℂ x mid) (i : K) :
    L.rhs x i =ᶠ[𝓝 mid] deriv (fun z => y (x z) i) := by
  have hlim : Tendsto x (𝓝 mid) (𝓝 0) := h0 ▸ ha.continuousAt
  filter_upwards [ha.eventually_analyticAt, hlim.eventually L.add] with t ht hadd
  let w z := x z - x t
  let c z := Sum.elim (y (x t)) (y (w z))
  have e : w t = 0 := sub_self _
  have ec : c t = coords y x t := by simp [c, coords, e]
  have hw : HasDerivAt w (fun j => deriv (fun z => x z j) t) t :=
    (hasDerivAt_pi.mpr fun j => ((analyticAt_pi_iff.mp ht) j).differentiableAt.hasDerivAt).sub_const _
  have hc : HasDerivAt c (velocity y x t) t := by
    apply hasDerivAt_pi.mpr
    rintro (j|j)
    · exact hasDerivAt_const ..
    · exact (L.analytic j).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t hw e.symm
  have hn : aeval (c t) L.D ≠ 0 := ec ▸ hadd.self_of_nhds.1
  have hd := (poly_deriv (L.P i) hc).fun_div (poly_deriv L.D hc) hn
  rw [ec] at hd
  refine (hd.congr_of_eventuallyEq ?_).deriv.symm
  have hw' : Tendsto w (𝓝 t) (𝓝 0) := e ▸ hw.continuousAt
  filter_upwards [hw'.eventually hadd] with z hz
  simpa [c, w] using hz.2 i

theorem matched {x x' : ℂ → J → ℂ} (h0 : x mid = 0) (h0' : x' mid = 0)
    (h : ∀ j, Matched σ n (fun z => x z j) (fun z => x' z j)) (i : K) :
    Matched σ n (fun z => y (x z) i) (fun z => y (x' z) i) := by
  have ha : AnalyticAt ℂ x mid := analyticAt_pi_iff.mpr fun j => (h j).left
  have ha' : AnalyticAt ℂ x' mid := analyticAt_pi_iff.mpr fun j => (h j).right
  induction n generalizing i with
  | zero =>
    exact .zero ((L.analytic i).comp_of_eq ha h0) ((L.analytic i).comp_of_eq ha' h0')
      (by rw [h0, h0']; exact fixed (L.y0 i))
  | succ n ih =>
    specialize ih (fun j => (h j).down (by omega))
    refine ((ih i).down (by omega)).succ (.congr ?_ (L.ode h0 ha i) (L.ode h0' ha' i))
    have hc : ∀ k, Matched σ n (fun z => coords y x z k) (fun z => coords y x' z k)
      | .inl j => ih j
      | .inr j => .const (fixed (L.y0 j))
    have hv (k) : Matched σ n (fun z => velocity y x z k) (fun z => velocity y x' z k) := by
      rcases k with j|j
      · exact .const (map_zero σ)
      simp only [velocity, Sum.elim_inr]
      simp_rw [lin _ (fun _ => deriv _ _)]
      exact .sum _ fun k => (h k).derivative.mul (.const (fixed (L.y1 j k)))
    unfold rhs
    dsimp only
    refine .div (.sub (.mul (.sum _ ?_) (matched_aeval _ hc))
      (.mul (matched_aeval _ hc) (.sum _ ?_))) ((matched_aeval _ hc).pow _) ?_
    · exact fun k => (hv k).mul (matched_aeval _ hc)
    · exact fun k => (hv k).mul (matched_aeval _ hc)
    · apply pow_ne_zero
      simp only [coords, h0]
      exact L.add.self_of_nhds.self_of_nhds.1

end Law

namespace Params

variable (p : Params)

theorem matched_w : Matched σ n p.w p.w := by
  have hc : cuts ∈ 𝓝 mid := by
    filter_upwards [continuous_re.continuousAt.eventually_ne
      (show mid.re ≠ 0 by norm_num [mid]), continuous_re.continuousAt.eventually_ne
      (show mid.re ≠ 1 by norm_num [mid])] with z h0 h1 using Or.inr ⟨h0,h1⟩
  induction n with
  | zero =>
    have ha : AnalyticAt ℂ p.w mid := DifferentiableOn.analyticAt
      (fun z hz => (p.w_deriv hz).differentiableAt.differentiableWithinAt) hc
    exact .zero ha ha (fixed p.w_half)
  | succ n ih =>
    have e : (fun z => p.w z * (z⁻¹ * p.u - (1-z)⁻¹ * p.v)) =ᶠ[𝓝 mid] deriv p.w :=
      mem_of_superset hc fun z hz => by
        simpa [sub_eq_add_neg] using (p.w_deriv hz).deriv.symm
    refine (ih.down (by omega)).succ (.congr (ih.mul (.sub (.mul ?_ ?_) (.mul ?_ ?_))) e e)
    · exact Matched.var.inv (by norm_num [mid])
    · exact .const (map_ratCast σ _)
    · exact ((Matched.const (map_one σ)).sub .var).inv (by norm_num [mid])
    · exact .const (map_ratCast σ _)

theorem matched_F :
    let f z := p.F true z - p.F true mid
    Matched σ n f f := by
  intro f
  have ha : AnalyticAt ℂ f mid := (p.analytic_F (mid_reg _)).sub analyticAt_const
  have h0 : Matched σ 0 f f := .zero ha ha (by simp [f])
  have e : p.w =ᶠ[𝓝 mid] deriv f :=
    (p.prim.deriv _ (mid_reg _)).mono fun z h => (h.sub_const _).deriv.symm
  cases n
  · exact h0
  exact h0.succ (p.matched_w.congr e e)

end Params

end OAI.NumberTheory.Transcendence.Exponential.Beta
