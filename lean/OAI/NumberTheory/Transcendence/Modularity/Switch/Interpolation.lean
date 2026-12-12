module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Interpolation and specialization

A little substitute for Hilbert irreducibility. We keep all of finitely many
analytic nonpolynomial branches away from rationals of a specific denominator.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Switch.Interpolation

open Polynomial Filter Topology

def Wild (a : ℝ) (f : ℝ → ℝ) : Prop :=
  AnalyticAt ℝ f a ∧ ∀ p : ℝ[X], ¬ (∀ᶠ x in 𝓝 a, f x = p.eval x)

variable {a : ℝ} {f : ℝ → ℝ}

theorem Wild.slope (hf : Wild a f) : Wild a (dslope f a) := by
  obtain ⟨⟨_,h⟩, hn⟩ := hf
  refine ⟨h.has_fpower_series_dslope_fslope.analyticAt, fun p hp ↦
    hn ((X-C a)*p+C (f a)) ?_⟩
  filter_upwards [hp] with x hx
  rw [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_C, ← hx,
    ← smul_eq_mul, sub_smul_dslope, sub_add_cancel]

theorem Wild.expansion (hf : Wild a f) (h : ℕ) :
    ∃ n ≥ h, ∃ (c : ℕ → ℝ) (g : ℝ → ℝ), ContinuousAt g a ∧ g a ≠ 0 ∧
      ∀ᶠ x in 𝓝 a, f x = ∑ i ∈ Finset.range n, (x-a)^i*c i
        + (x-a)^n*g x := by
  induction h generalizing f with
  | zero =>
    obtain ⟨n,g,hg,h0,e⟩ := hf.1.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
      (by simpa using hf.2 0)
    exact ⟨n,n.zero_le,0,g,hg.continuousAt,h0,by simpa using e⟩
  | succ h ih =>
    obtain ⟨n,l,c,g,hg,h0,e⟩ := ih hf.slope
    refine ⟨n+1,Nat.succ_le_succ l,(fun i ↦ i.casesOn (f a) c),g,hg,h0,?_⟩
    filter_upwards [e] with x hx
    have eq := sub_smul_dslope f a x
    rw [hx,smul_eq_mul] at eq
    simp [Finset.sum_range_succ', pow_succ', mul_assoc, ← Finset.mul_sum]
    linear_combination -eq

private theorem weights {n : ℕ} {v : Fin (n+1) → ℤ} (hv : Function.Injective v) :
    ∃ w : Fin (n+1) → ℤ,
      (∑ i, (w i : ℝ) * (v i : ℝ)^n) ≠ 0 ∧
      ∀ j < n, (∑ i, (w i : ℝ) * (v i : ℝ)^j) = 0 := by
  let A := Matrix.vandermonde v
  have he (i) := Matrix.ext_iff.mpr A.adjugate_mul (Fin.last n) i
  simp only [Matrix.mul_apply, A, Matrix.vandermonde_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul] at he
  refine ⟨A.adjugate (Fin.last n), ?_, fun j hj => ?_⟩
  · have : (∑ i, A.adjugate (Fin.last n) i * (v i)^n) = A.det := by
      simpa using he (Fin.last n)
    exact_mod_cast this.trans_ne (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
  · have ne : Fin.last n ≠ ⟨j, hj.trans (Nat.lt_succ_self _)⟩ :=
      fun h => hj.ne' (congrArg Fin.val h)
    specialize he ⟨j,hj.trans (Nat.lt_succ_self _)⟩
    rw [ite_eq_right ne,mul_zero] at he
    exact_mod_cast he

def whole (K : Type*) [Ring K] := (Int.castRingHom K).range

theorem Wild.avoid (hf : Wild a f)
    {A : Type*} (u : Ultrafilter A) (N : A → ℝ)
    (hu : Tendsto N (u : Filter A) atTop)
    {D : ℝ} (hD : D ≠ 0) (h : ℕ) :
    ∀ᶠ i : ℤ in cofinite, ∀ᶠ x in (u : Filter A),
      D * N x ^ h * f (a + i / N x) ∉ whole ℝ := by
  let bad (i : ℤ) (x : A) := D * N x ^ h * f (a + i / N x) ∈ whole ℝ
  by_contra hn
  have hi : {i | ∀ᶠ x in (u : Filter A), bad i x}.Infinite := by
    rw [← frequently_cofinite_iff_infinite]
    intro he
    apply hn
    filter_upwards [he] with i hi
    exact (u.mem_or_compl_mem {x | bad i x}).resolve_left hi
  obtain ⟨n,nh,c,g,hg,h0,e⟩ := hf.expansion (h+1)
  let m := n-h
  have mp : m ≠ 0 := by unfold m; omega
  have me : h + m = n := Nat.add_sub_of_le (by omega)
  let l := hi.natEmbedding _
  let v (i : Fin (n+1)) : ℤ := (l i).1
  obtain ⟨w,hw,hw'⟩ := weights (v := v)
    ((Subtype.val_injective.comp l.injective).comp Fin.val_injective)
  let z i x := a + v i / N x
  have hz i : Tendsto (z i) (u : Filter A) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      ((tendsto_const_nhds (x := (v i : ℝ))).div_atTop hu)
  let S x := ∑ i, (w i : ℝ) * (v i : ℝ)^n * g (z i x)
  have ht : Tendsto S (u : Filter A)
      (𝓝 ((∑ i, (w i : ℝ) * (v i : ℝ)^n) * g a)) := by
    rw [Finset.sum_mul]
    exact tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.mul (hg.tendsto.comp (hz i)))
  have small : Tendsto (fun x ↦ D * S x / N x ^ m) (u : Filter A) (𝓝 0) :=
    (tendsto_const_nhds.mul ht).div_atTop ((tendsto_pow_atTop mp).comp hu)
  have : ∀ᶠ _ in (u : Filter A), False := by
    filter_upwards [small.eventually (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
      zero_lt_one), ht.eventually_ne (mul_ne_zero hw h0), hu.eventually (eventually_gt_atTop 0),
      eventually_all.mpr (fun i => (hz i).eventually e),
      eventually_all.mpr (show ∀ i, ∀ᶠ x in (u : Filter A), bad (v i) x from
        fun i => (l i).2)] with x sm sn nx ex wx
    have eS : (∑ i, (w i : ℝ)*f (z i x)) = S x / N x ^ n := by
      simp_rw [ex, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      have ez i : z i x - a = v i / N x := add_sub_cancel_left _ _
      simp_rw [ez,div_pow]
      rw [Finset.sum_eq_zero (s := Finset.range n)]
      · unfold S
        rw [zero_add]
        conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      · intro j hj
        calc
          _ = (∑ i, (w i : ℝ)*(v i : ℝ)^j) * (c j / N x ^ j) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => by ring)
          _ = 0 := by rw [hw' j (Finset.mem_range.mp hj), zero_mul]
    have eb : D * S x / N x ^ m ∈ whole ℝ := by
      have eq : D * S x / N x ^ m = D * N x ^ h * (∑ i, (w i : ℝ)*f (z i x)) := by
        rw [eS, show N x ^ n = N x ^ h * N x ^ m from me ▸ pow_add (N x) h m]
        field_simp
      rw [eq, Finset.mul_sum]
      refine (whole ℝ).sum_mem (fun i _ => ?_)
      rw [mul_left_comm]
      exact mul_mem (intCast_mem _ _) (wx i)
    obtain ⟨k,(hk : (k : ℝ) = _)⟩ := eb
    have lo : -1 < k := by exact_mod_cast sm.1.trans_eq hk.symm
    have hi : k < 1 := by exact_mod_cast hk.trans_lt sm.2
    have : k = 0 := by omega
    rw [this, Int.cast_zero] at hk
    exact div_ne_zero (mul_ne_zero hD sn) (pow_ne_zero _ nx.ne') hk.symm
  exact this.exists.choose_spec

theorem denominators (a : ℚ) (p : ℚ[X]) :
    ∃ D : ℕ, D ≠ 0 ∧ ∃ h : ℕ, ∀ (i : ℤ) (n : ℕ), n ≠ 0 →
      D * (n : ℚ)^h * p.eval (a + i/n) ∈ whole ℚ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D,d,h,hp⟩ := hp
    obtain ⟨E,e,k,hq⟩ := hq
    refine ⟨D*E,mul_ne_zero d e,h+k,fun i n hn => ?_⟩
    have hD : D * (n : ℚ)^h ∈ whole ℚ :=
      mul_mem (natCast_mem _ _) (pow_mem (natCast_mem _ _) _)
    have hE : E * (n : ℚ)^k ∈ whole ℚ :=
      mul_mem (natCast_mem _ _) (pow_mem (natCast_mem _ _) _)
    rw [eval_add,Nat.cast_mul, pow_add]
    convert add_mem (mul_mem (hp i n hn) hE) (mul_mem (hq i n hn) hD) using 1
    ring_nf
  | monomial h c =>
    refine ⟨c.den * a.den^h,mul_ne_zero c.den_ne_zero (pow_ne_zero _ a.den_ne_zero),h,
      fun i n hn => ?_⟩
    refine ⟨c.num * (a.num*n + i*a.den)^h, ?_⟩
    have e : (a.num : ℚ)*n + i*a.den = a.den*n*(a+i/n) := by
      rw [← Rat.den_mul_eq_num]; field_simp
    rw [eval_monomial, Int.coe_castRingHom]
    push_cast
    rw [e, ← c.den_mul_eq_num, mul_pow, mul_pow]
    ring

theorem denom_cubic (D E : ℕ) {p q x : ℚ} (hp : D*p ∈ whole ℚ) (hq : E*q ∈ whole ℚ)
    (e : x^3 - p*x - q = 0) : (D : ℝ)*E*x ∈ whole ℝ := by
  obtain ⟨m,(hm : (m : ℚ) = _)⟩ := hp
  obtain ⟨n,(hn : (n : ℚ) = _)⟩ := hq
  have h : (x.den : ℤ) ∣ (D:ℤ)*E := by
    apply (x.isCoprime_num_den.symm.pow_right (n := 3)).dvd_of_dvd_mul_left
    refine ⟨x.den * (m*x.num*E + n*x.den*D), ?_⟩
    apply_fun (fun i : ℤ => (i : ℚ)) using Int.cast_injective
    push_cast
    rw [hm,hn,← x.den_mul_eq_num]
    linear_combination (x.den : ℚ)^3 * (D : ℚ)* (E : ℚ)*e
  obtain ⟨k,hk⟩ := h
  refine ⟨k*x.num,?_⟩
  suffices (k : ℚ)*x.num = (D : ℚ)*E*x by
    rw [Int.coe_castRingHom]
    simpa using congrArg (fun r : ℚ => (r : ℝ)) this
  have hk' : (D : ℚ)*E = x.den*(k : ℚ) := by exact_mod_cast hk
  rw [hk', ← x.den_mul_eq_num]
  ring

def denominator (n : ℕ) := n.factorial + 1

def U : Ultrafilter ℕ := Ultrafilter.of atTop

/-- A filter concentrating at a rational in all ordinary completions. -/
def samples (a : ℚ) : Filter ℚ :=
  (atTop.curry (U : Filter ℕ)).map
    (fun i : ℕ × ℕ => a + i.1.factorial / denominator i.2)

theorem eventually_samples {a : ℚ} {P : ℚ → Prop} :
    (∀ᶠ x in samples a, P x) ↔
      ∀ᶠ i : ℕ in atTop, ∀ᶠ n in (U : Filter ℕ), P (a + i.factorial / denominator n) := by
  rw [samples,eventually_map,eventually_curry_iff]

instance (a : ℚ) : (samples a).NeBot := by
  refine ⟨fun h => ?_⟩
  have : ∀ᶠ _ in samples a, False := by simp [h]
  exact (eventually_samples.mp this).exists.choose_spec.exists.choose_spec

theorem den_large :
    Tendsto (fun n => (denominator n : ℝ)) (U : Filter ℕ) atTop := by
  refine tendsto_natCast_atTop_atTop.comp ((tendsto_atTop_mono
    (fun n => n.self_le_factorial.trans (Nat.le_succ _)) tendsto_id).mono_left
      (Ultrafilter.of_le _))

theorem tendsto_real (a : ℚ) : Tendsto (↑) (samples a) (𝓝 (a : ℝ)) := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro s hs
  refine eventually_samples.mpr (Eventually.of_forall (fun i => ?_))
  push_cast
  have h := (tendsto_const_nhds (x := (a : ℝ))).add
    ((tendsto_const_nhds (x := (i.factorial : ℝ))).div_atTop den_large)
  rw [add_zero] at h
  exact h hs

theorem Wild.exclude {a : ℚ} (h : Wild a f) (p q : ℚ[X]) :
    ∀ᶠ x in samples a, ∀ y : ℚ, y^3 - p.eval x * y - q.eval x = 0 → f x ≠ y := by
  obtain ⟨D,d,k,hp⟩ := denominators a p
  obtain ⟨E,e,l,hq⟩ := denominators a q
  have he := h.avoid U _ den_large
    (show (D : ℝ) * E ≠ 0 by exact_mod_cast mul_ne_zero d e) (k+l)
  have ht : Tendsto (fun i : ℕ => (i.factorial : ℤ)) atTop cofinite :=
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono Nat.self_le_factorial tendsto_id)).mono_right atTop_le_cofinite
  rw [eventually_samples]
  filter_upwards [ht.eventually he] with i hi
  filter_upwards [hi] with n hn y hy ewy
  have nd : denominator n ≠ 0 := Nat.succ_ne_zero _
  specialize hp i.factorial _ nd
  specialize hq i.factorial _ nd
  have hm := denom_cubic (D * denominator n ^ k) (E * denominator n ^ l)
    (by simpa using hp) (by simpa using hq) hy
  push_cast at hn ewy hm
  apply hn
  rw [ewy, pow_add]
  convert hm using 1
  ring_nf

theorem analytic_poly (p : ℝ[X]) : AnalyticAt ℝ (fun x ↦ p.eval x) a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [eval_add]; exact hp.add hq
  | monomial n c =>
    simp_rw [eval_monomial]
    exact analyticAt_const.mul (analyticAt_id.pow n)

theorem branch (hf : AnalyticAt ℝ f a) {b : ℝ} {n : ℕ} (hn : n ≠ 0)
    (he : b^n = f a) (hb : f a ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g a ∧ ∀ᶠ x in 𝓝 a, g x ^ n = f x := by
  let u : ℝ → ℝ := fun x => x ^ n
  have hu : AnalyticAt ℝ u b := analyticAt_id.pow n
  have nz : b ≠ 0 := fun h => hb (by rw [← he,h,zero_pow hn])
  have hd : deriv u b ≠ 0 := by simp [u, hn, nz]
  have ha := hu.analyticAt_localInverse hd
  have h := hu.hasStrictDerivAt.eventually_right_inverse hd
  change u b = _ at he
  rw [he] at ha h
  exact ⟨_, ha.comp hf, hf.continuousAt.eventually h⟩

theorem sqrt_branch (hf : AnalyticAt ℝ f a) (h : 0 < f a) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g a ∧ ∀ᶠ x in 𝓝 a, g x ^ 2 = f x :=
  branch hf (by decide) (Real.sq_sqrt h.le) h.ne'

private theorem cube_root (z : ℝ) : ∃ t : ℝ, t^3 = z := by
  let t := |z|+1
  have ht : |z| ≤ t^3 :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (by simp) (by decide))
  apply intermediate_value_univ (-t) t (f := fun t => t^3) (by fun_prop)
  rw [show (-t)^3 = -(t^3) by ring]
  exact abs_le.mp ht

theorem cubic_branch {c d : ℝ → ℝ} (hc : AnalyticAt ℝ c a) (hd : AnalyticAt ℝ d a)
    (h : c a ^ 3 < d a ^ 2) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g a ∧
      ∀ᶠ x in 𝓝 a, g x ^ 3 - 3 * c x * g x - 2 * d x = 0 := by
  obtain ⟨s,hs,es,hn⟩ : ∃ s : ℝ → ℝ, AnalyticAt ℝ s a ∧
      (∀ᶠ x in 𝓝 a, s x ^ 2 = d x ^ 2 - c x ^ 3) ∧ d a + s a ≠ 0 := by
    obtain ⟨s,hs,es⟩ := sqrt_branch ((hd.pow 2).sub (hc.pow 3)) (sub_pos.mpr h)
    change ∀ᶠ x in 𝓝 a, s x ^ 2 = d x ^ 2 - c x ^ 3 at es
    by_cases hn : d a + s a = 0
    · refine ⟨-s,hs.neg,by simpa using es,?_⟩
      intro hz
      rw [Pi.neg_apply] at hz
      have : s a = 0 := by linarith
      have e := es.self_of_nhds
      rw [this] at e
      linarith
    exact ⟨s,hs,es,hn⟩
  obtain ⟨b,hb⟩ := cube_root (d a + s a)
  obtain ⟨u,hu,eu⟩ := branch (hd.add hs) (by decide : 3 ≠ 0) hb hn
  change ∀ᶠ x in 𝓝 a, u x ^ 3 = d x + s x at eu
  have nz : u a ≠ 0 := fun z => hn (by rw [← eu.self_of_nhds,z]; ring)
  refine ⟨fun x => u x + c x / u x, hu.add (hc.div hu nz), ?_⟩
  filter_upwards [eu, es, hu.continuousAt.eventually_ne nz] with x h1 h2 h3
  field_simp
  linear_combination (u x ^ 3 - d x + s x) * h1 + h2

theorem cubic_unique {c d x y : ℝ} (h : c^3 < d^2)
    (hx : x^3 - 3*c*x - 2*d = 0) (hy : y^3 - 3*c*y - 2*d = 0) :
    x = y := by
  by_contra hn
  have e : x^2 + x*y + y^2 - 3*c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hx - hy
  have z : 4*(c^3 - d^2) = (x^2-c)^2 * ((x+2*y)^2/3) := by
    linear_combination (x^3 - 3*c*x + 2*d) * hx - 4*(x^2-c)^2*e/3
  have : 0 ≤ 4*(c^3 - d^2) := by rw [z]; positivity
  linarith

def realPoly (p : ℚ[X]) : ℝ[X] := p.map (algebraMap ℚ ℝ)

@[simp]
theorem eval_realPoly (p : ℚ[X]) (x : ℚ) : (realPoly p).eval (x : ℝ) = p.eval x := by
  exact eval_map_apply (algebraMap ℚ ℝ) x

theorem nonsquare {a : ℚ} (p : ℚ[X]) (hpos : 0 < p.eval a)
    (h : ∀ P : ℝ[X], P^2 ≠ realPoly p) :
    ∀ᶠ x in samples a, ¬ IsSquare (p.eval x) := by
  have hr : 0 < (realPoly p).eval (a : ℝ) := by simpa using hpos
  obtain ⟨g,hg,e⟩ := sqrt_branch (analytic_poly _) hr
  have hw : Wild a g := by
    refine ⟨hg, fun P hp => h P (eq_of_infinite_eval_eq _ _ (infinite_of_mem_nhds (a : ℝ) ?_))⟩
    filter_upwards [hp,e] with x hx he
    simpa only [Set.mem_ofPred_eq,eval_pow,←hx] using he
  filter_upwards [(tendsto_real a).eventually e, hw.exclude p 0] with x he hn
  rintro ⟨y,hy⟩
  have eq : g x ^ 2 = (y : ℝ)^2 := by simpa [hy,pow_two] using he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h1|h2
  · exact hn y (by rw [hy,eval_zero]; ring) h1
  exact hn (-y) (by rw [hy,eval_zero]; ring) (by simpa using h2)

theorem cubic {a : ℚ} (c d : ℚ[X]) (h : c.eval a ^ 3 - d.eval a ^ 2 < 0)
    (hn : ∀ P : ℝ[X], P^3 - 3*realPoly c*P - 2*realPoly d ≠ 0) :
    ∀ᶠ x in samples a, c.eval x ^ 3 - d.eval x ^ 2 < 0 ∧
      ∀ y : ℚ, y^3 - 3*c.eval x*y - 2*d.eval x ≠ 0 := by
  have hr : (realPoly c).eval (a : ℝ)^3 < (realPoly d).eval (a : ℝ)^2 := by
    rw [eval_realPoly,eval_realPoly]; exact_mod_cast sub_neg.mp h
  obtain ⟨g,hg,e⟩ := cubic_branch (analytic_poly _) (analytic_poly _) hr
  have hw : Wild a g := by
    refine ⟨hg, fun P hp => hn P (eq_of_infinite_eval_eq _ _ (infinite_of_mem_nhds (a : ℝ) ?_))⟩
    filter_upwards [hp,e] with x hx he
    simpa [←hx] using he
  have hlt := (analytic_poly _).continuousAt.pow 3 |>.eventually_lt
    ((analytic_poly _).continuousAt.pow 2) hr
  filter_upwards [(tendsto_real a).eventually e, (tendsto_real a).eventually hlt,
    hw.exclude (3*c) (2*d)] with x he hl hh
  change (realPoly c).eval (x : ℝ)^3 < (realPoly d).eval (x : ℝ)^2 at hl
  refine ⟨sub_neg.mpr ?_, fun y hy => hh y (by simpa using hy) (cubic_unique hl he ?_)⟩
  · rw [eval_realPoly,eval_realPoly] at hl
    exact_mod_cast hl
  rw [eval_realPoly,eval_realPoly]
  exact_mod_cast hy

end OAI.NumberTheory.Transcendence.Modularity.Switch.Interpolation
