module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.JetBasic
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext

/-! Taylor jets and detection on lines. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Groups Filter Topology Asymptotics MvPolynomial

variable {ι : Type} {r s : ℕ}

private theorem order_of_little {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : f =o[𝓝 0] (fun z => z^r)) :
    (r : ℕ∞) < (taylorSeries 0 f).order := by
  rw [order_taylorSeries hf]
  by_contra! h'
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (h'.trans_lt (by simp)).ne
  obtain ⟨g,hg,hg0,e⟩ := hf.analyticOrderAt_eq_natCast.mp hn.symm
  apply hg0
  have hnr : n ≤ r := by rw [← hn] at h'; exact_mod_cast h'
  have h1 : f =o[𝓝 0] (fun z => z ^ n) := by
    rcases hnr.eq_or_lt with rfl|h2
    · exact h
    exact h.trans (isLittleO_pow_pow h2)
  refine tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (show Tendsto g (𝓝[≠] 0) (𝓝 0) from ?_)
  apply (h1.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz0
  have hne : z ≠ 0 := hz0
  rw [hz, sub_zero, smul_eq_mul]
  field_simp

private theorem analytic_poly (p : MvPolynomial ι ℂ) (v : ι → ℂ) :
    AnalyticAt ℂ (fun z : ℂ => eval (z • v) p) 0 := by
  simp_rw [← aeval_eq_eval]
  apply AnalyticAt.aeval_mvPolynomial
  simp only [Pi.smul_apply]
  fun_prop

theorem line_poly (p : MvPolynomial ι ℂ) (v : ι → ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries 0 (fun z => eval (z • v) p)) =
      eval v (homogeneousComponent n p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q a b =>
    simp only [map_add]
    rw [taylorSeries_fun_add (analytic_poly ..) (analytic_poly ..), map_add, a, b]
  | monomial d c =>
    have e : homogeneousComponent n (monomial d c) =
        if n = d.degree then monomial d c else 0 := by
      ext x
      rw [coeff_homogeneousComponent]
      split_ifs <;> simp [coeff_monomial] <;> grind
    have h (z : ℂ) : eval (z • v) (monomial d c) =
        eval v (monomial d c) * z^d.degree := by
      rw [eval_monomial, eval_monomial]
      simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      rw [mul_comm (z^_), mul_assoc]
      rfl
    simp_rw [h]
    rw [e, taylorSeries_fun_mul analyticAt_const (by fun_prop),
      taylorSeries_fun_pow (f := fun z => z) analyticAt_id, taylorSeries_const, taylorSeries_fun_id, map_zero,
      add_zero, PowerSeries.coeff_C_mul_X_pow]
    split <;> simp

theorem little_comp {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F]
    {f : F → ℂ} {g : E → F}
    (hf : f =o[𝓝 0] (fun x => ‖x‖^r)) (hg : DifferentiableAt ℂ g 0)
    (h0 : g 0 = 0) :
    (fun x => f (g x)) =o[𝓝 0] (fun x => ‖x‖^r) := by
  refine (hf.comp_tendsto (k := g)
    (by simpa [h0] using hg.continuousAt.tendsto)).trans_isBigO ?_
  simpa [h0,Function.comp_def] using hg.isBigO_sub.norm_norm.pow r

private theorem poly_zero [Fintype ι] (p : MvPolynomial ι ℂ)
    (h : (fun x => eval x p) =o[𝓝 0] (fun x => ‖x‖^r)) :
    Jet.mk r p = 0 := by
  rw [Jet.mk_eq_zero]
  intro d hd
  have : homogeneousComponent d.degree p = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [← line_poly, map_zero]
    refine PowerSeries.coeff_of_lt_order _ ((Nat.cast_le.mpr hd).trans_lt
      (order_of_little (analytic_poly ..) ?_))
    apply isLittleO_norm_right.mp
    simp only [norm_pow]
    exact little_comp (g := fun z : ℂ => z • v) h (by fun_prop) (by simp)
  simpa [coeff_homogeneousComponent] using congrArg (fun (q : MvPolynomial ι ℂ) => q.coeff d) this

variable [Fintype ι] {f : (ι → ℂ) → ℂ}

theorem jet_eq_mk (p : MvPolynomial ι ℂ)
    (h : (fun x => f x - p.eval x) =o[𝓝 0] (fun x => ‖x‖^r)) :
    jet r f = Jet.mk r p := by
  unfold jet
  split
  · rename_i he
    rw [← sub_eq_zero, ← map_sub]
    apply poly_zero
    simpa using h.sub he.choose_spec
  · exact False.elim (by rename_i hn; exact hn ⟨p,h⟩)

private theorem diag_poly {n : ℕ}
    (B : MultilinearMap ℂ (fun _ : Fin n => ι → ℂ) ℂ) :
    ∃ p : MvPolynomial ι ℂ, ∀ x, p.eval x = B (fun _ => x) := by
  classical
  let v (i : ι) : ι → ℂ := Pi.single i 1
  refine ⟨∑ e : Fin n → ι, (∏ j, X (e j)) * C (B (fun j => v (e j))), fun x => ?_⟩
  have hx : ∑ i, x i • v i = x := by
    ext; simp [v,Pi.single_apply]
  conv => rhs; rw [← hx]
  rw [B.map_sum (fun _ i => x i • v i), map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [B.map_smul_univ (fun j => x (e j))]
  simp

theorem jet_poly (r : ℕ) (hf : AnalyticAt ℂ f 0) :
    ∃ p : MvPolynomial ι ℂ, jet r f = Jet.mk r p ∧
      (fun x => f x - p.eval x) =o[𝓝 0] (fun x => ‖x‖^r) := by
  obtain ⟨b,hb⟩ := hf
  choose p hp using fun n => diag_poly (b n).toMultilinearMap
  let q := ∑ n ∈ Finset.range (r+1), p n
  have hq (x) : eval x q = b.partialSum (r+1) x := by
    simp [q, hp, FormalMultilinearSeries.partialSum]
  have h : (fun x => f x - q.eval x) =o[𝓝 0] (fun x => ‖x‖^r) := by
    simp_rw [hq]
    have hb' := hb.isBigO_sub_partialSum_pow (r+1)
    simp only [zero_add] at hb'
    exact hb'.trans_isLittleO ((isLittleO_pow_pow (Nat.lt_succ_self r)).comp_tendsto
      (k := fun x => ‖x‖) (by simpa using (tendsto_id (α := ι → ℂ) (x := 𝓝 0)).norm))
  exact ⟨q, jet_eq_mk _ h, h⟩

namespace Jet

/-- Degree n homogeneous constituent, zero above truncation degree. -/
def homogeneous (n : ℕ) : Jet ι r →ₗ[ℂ] MvPolynomial ι ℂ :=
  if hn : n ≤ r then
    ((MvPolynomial.idealOfVars ι ℂ ^ (r+1)).restrictScalars ℂ).liftQ (homogeneousComponent n)
      (by
        intro p hp
        rw [LinearMap.mem_ker]
        ext d
        rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
        split
        · exact (mem_pow_idealOfVars_iff' ..).mp hp d (by omega)
        · rfl)
  else 0

omit [Fintype ι] in
theorem homogeneous_mk {n} (hn : n ≤ r) (p : MvPolynomial ι ℂ) :
    homogeneous n (mk r p) = homogeneousComponent n p := by
  erw [homogeneous,dite_eq_left hn]; rfl

omit [Fintype ι] in
theorem coeff_homogeneous (n : ℕ) (z : Jet ι r) (d) :
    (homogeneous n z).coeff d = if d.degree = n then coeff d z else 0 := by
  obtain ⟨p,rfl⟩ := mk_surjective r z
  by_cases hn : n ≤ r
  · rw [homogeneous_mk hn]
    refine (coeff_homogeneousComponent n p d).trans ?_
    split; rw [coeff_mk (by omega)]; rfl
  · erw [homogeneous, dite_eq_right hn, LinearMap.zero_apply]
    have hz : (0 : MvPolynomial ι ℂ).coeff d = 0 := rfl
    rw [hz]
    split; rw [coeff_eq_zero (by omega)]; rfl

def line (v : ι → ℂ) (n : ℕ) : Jet ι r →ₗ[ℂ] ℂ :=
  (MvPolynomial.aeval v).toLinearMap.comp (homogeneous n)

omit [Fintype ι] in
theorem line_apply (v : ι → ℂ) (n : ℕ) (z : Jet ι r) :
    line v n z = MvPolynomial.eval v (homogeneous n z) :=
  congrFun (aeval_eq_eval v) _

omit [Fintype ι] in
theorem line_mk (v : ι → ℂ) {n} (hn : n ≤ r) (p : MvPolynomial ι ℂ) :
    line v n (mk r p) =
      PowerSeries.coeff n (taylorSeries 0 (fun z => p.eval (z • v))) := by
  rw [line_poly, line_apply, homogeneous_mk hn]

omit [Fintype ι] in
@[simp] theorem line_zero (v : ι → ℂ) (z : Jet ι r) :
    line v 0 z = constant z := by
  obtain ⟨p,rfl⟩ := mk_surjective r z
  rw [line_mk _ (by omega), PowerSeries.coeff_zero_eq_constantCoeff]
  simp [MvPolynomial.eval_zero]

omit [Fintype ι] in
theorem line_ext {x y : Jet ι r}
    (h : ∀ v n, n ≤ r → line v n x = line v n y) : x = y := by
  ext d hd
  have e : homogeneous d.degree x = homogeneous d.degree y :=
    MvPolynomial.funext fun v => by simpa only [line_apply] using h v d.degree hd
  simpa [coeff_homogeneous] using congrArg (fun (q : MvPolynomial ι ℂ) => q.coeff d) e

omit [Fintype ι] in
theorem line_mul (v : ι → ℂ) {n} (hn : n ≤ r) (x y : Jet ι r) :
    line v n (x * y) = ∑ i ∈ Finset.antidiagonal n, line v i.1 x * line v i.2 y := by
  obtain ⟨p,rfl⟩ := mk_surjective r x
  obtain ⟨q,rfl⟩ := mk_surjective r y
  rw [← map_mul, line_mk v hn]
  simp only [map_mul]
  rw [taylorSeries_fun_mul (analytic_poly ..) (analytic_poly ..), PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_antidiagonal] at hi
  rw [line_mk v (by omega), line_mk v (by omega)]

end Jet

theorem line_jet (hf : AnalyticAt ℂ f 0) (v : ι → ℂ) {n} (hn : n ≤ r) :
    Jet.line v n (jet r f) = PowerSeries.coeff n (taylorSeries 0 (fun z => f (z • v))) := by
  obtain ⟨p,e,h⟩ := jet_poly r hf
  have ha : AnalyticAt ℂ (fun z : ℂ => f (z • v)) 0 := by
    apply AnalyticAt.comp (by simpa) (by fun_prop)
  rw [e, Jet.line_mk v hn]
  symm
  rw [← sub_eq_zero, ← map_sub, ← taylorSeries_sub ha (analytic_poly ..)]
  refine PowerSeries.coeff_of_lt_order _ ((Nat.cast_le.mpr hn).trans_lt
    (order_of_little (ha.sub (analytic_poly ..)) ?_))
  apply isLittleO_norm_right.mp
  simp only [norm_pow]
  exact little_comp (g := fun z : ℂ => z • v) h (by fun_prop) (by simp)

theorem constant_jet (r : ℕ) (hf : AnalyticAt ℂ f 0) :
    Jet.constant (jet r f) = f 0 := by
  simpa [PowerSeries.coeff_zero_eq_constantCoeff] using line_jet hf 0 (Nat.zero_le r)

theorem linear_jet (hf : AnalyticAt ℂ f 0) (v : ι → ℂ) (hr : 1 ≤ r) :
    Jet.line v 1 (jet r f) = fderiv ℂ f 0 v := by
  rw [line_jet hf v hr, coeff_one_taylorSeries]
  have hv : HasDerivAt (fun z : ℂ => z • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).smul_const v
  have h : HasFDerivAt f (fderiv ℂ f 0) ((0:ℂ) • v) := by
    simpa using hf.differentiableAt.hasFDerivAt
  exact (h.comp_hasDerivAt 0 hv).deriv

omit [Fintype ι] in
theorem Jet.line_ext_rat {x y : Jet ι r}
    (h : ∀ (v : ι → ℚ) n, n ≤ r →
      line (fun i => v i) n x = line (fun i => v i) n y) :
    x = y := by
  apply line_ext
  intro v n hn
  rw [line_apply, line_apply]
  congr 1
  apply MvPolynomial.funext_set (fun _ => Set.range (Rat.cast : ℚ → ℂ))
    (fun _ => Set.infinite_range_of_injective Rat.cast_injective)
  intro t ht
  choose w hw using fun i => ht i trivial
  obtain rfl : t = _ := (funext hw).symm
  simpa [line_apply] using h w n hn

omit [Fintype ι] in
theorem Jet.line_twist (σ : GalC) (v : ι → ℂ) (n : ℕ) (z : Jet ι r) :
    line (fun i => σ (v i)) n (twist σ z) = σ (line v n z) := by
  have : homogeneous n (twist σ z) =
      MvPolynomial.map σ.toRingHom (homogeneous n z) := by
    ext d
    rw [coeff_map]
    have e := coeff_homogeneous n (twist σ z) d
    have e' := congrArg σ (coeff_homogeneous n z d)
    refine e.trans (?_ : _ = σ ((homogeneous n z).coeff d))
    refine Eq.trans ?_ e'.symm
    split
    · exact coeff_twist ..
    · simp_all
  rw [line_apply, line_apply, this]
  induction (homogeneous n z) using MvPolynomial.induction_on with
  | C => simp
  | add _ _ a b => simp only [map_add, a, b]
  | mul_X _ _ a => simp only [map_mul, a, map_X, eval_X]

omit [Fintype ι] in
theorem Jet.rational_line {K : Type} [Field K] [Algebra K ℂ]
    (z : Jet ι r) (h : ∀ (v : ι → ℚ) n, n ≤ r →
      line (fun i => v i) n z ∈ Set.range (algebraMap K ℂ)) :
    IsRationalPoint K z := by
  intro σ hσ
  apply line_ext_rat
  intro v n hn
  obtain ⟨x,hx⟩ := h v n hn
  have := line_twist σ (fun i => v i) n z
  rw [← hx, hσ] at this
  simpa [hx] using this

end OAI.NumberTheory.Transcendence.MixedTate.Jets
