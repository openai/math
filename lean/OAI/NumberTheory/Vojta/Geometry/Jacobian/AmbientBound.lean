module

public import OAI.NumberTheory.Vojta.Geometry.Jacobian.ObstructionCriterion
public import OAI.NumberTheory.Vojta.Geometry.WittTransition.JacobianPolynomial
import OAI.NumberTheory.Vojta.Geometry.Jacobian.WittRetraction
import OAI.NumberTheory.ABC.Witt.Basic
import OAI.NumberTheory.ABC.Witt.Bounds
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.Transcendence.Arith MvPolynomial OAI.NumberTheory.ABC.Witt Filter

variable {I A : Type} (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)

-- ambient variables: input, and one output tuple for each chart
local notation "σ" => I ⊕ (A × I)
open Sum (inl inr)

-- Equations of the graph, i.e. errors giving correction E/Z to each row.
private def E : σ → MvPolynomial σ ℤ
  | .inl _ => 0
  | .inr (a, i) => rename inl (N a i) - rename inl Z * X (inr (a, i))

private def pts (p : ℕ) : Set (σ → ℤ) :=
  { ξ | (eval (ξ ∘ inl) Z : ZMod p) ≠ 0 ∧ ∀ i, eval ξ (E Z N i) = 0 }

-- Weighted cost allowance per row = indicator of that chart block plus error.
private def cost [DecidableEq A] (δ : ℝ) (a : A) : σ → ℝ :=
  fun i => Sum.elim (fun _ => 0) (fun j => if j.1 = a then 1 else 0) i + δ

private lemma zEval {T : Type} [CommRing T] (x : I → ℤ) (g : MvPolynomial I ℤ) :
    aeval (fun i => (x i : T)) g = ↑(eval x g) := by
  rw [← aeval_eq_eval]
  exact (zmap (Int.castRingHom T) ..).symm

private lemma red_ne {x : ℤ} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, (x : ZMod p) ≠ 0 := by
  filter_upwards [eventually_gt_atTop x.natAbs] with p hp h
  apply hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) _)
  simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)

private lemma eventually_basePoly_ne (s : ℕ) [NeZero s] {g : MvPolynomial I ℤ} (hg : g ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], basePoly p s g ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, eval x g ≠ 0 := by
    by_contra! he
    exact hg (MvPolynomial.funext fun z => by simp [he])
  filter_upwards [red_ne hx] with p hp _ h
  apply_fun waeval (fun i => (x i : W p s (ZMod p))) at h
  rw [map_zero, waeval_basePoly, zEval, map_intCast] at h
  exact hp h

private lemma waeval_rename {p s : ℕ} {T : Type} [CommRing T] [Algebra (ZMod p) T]
    (pr : I → A) (x : A → W p s T) (f : WP I s (ZMod p)) :
    waeval x (rename (Prod.map pr id) f) = waeval (x ∘ pr) f :=
  aeval_rename ..

private lemma rename_basePoly {p s : ℕ} [NeZero s] [Fact p.Prime]
    (pr : I → A) (g : MvPolynomial I ℤ) :
    rename (Prod.map pr id) (basePoly p s g) = basePoly p s (rename pr g) := by
  rw [← waeval_wx (p := p) (rename _ _), waeval_rename,
    ← waeval_wx (p := p) (basePoly p s (rename pr g)),
    waeval_basePoly, waeval_basePoly, aeval_rename]

private def index (a : A) : I ⊕ I → σ :=
  Sum.elim inl (fun i => inr (a, i))

variable [DecidableEq I] [DecidableEq A]

private lemma rename_cost {p s : ℕ} {f : WP (I ⊕ I) s (ZMod p)} {δ d : ℝ}
    (hx : Deg (scaledWt p (Sum.elim (fun _ => 1) (fun _ => 0))) (δ * d) f)
    (hy : ∀ i, Deg (scaledWt p (fun j => if j = Sum.inr i then 1 else 0)) ((1 + δ) * d) f)
    (a : A) (i : σ) :
    Deg (scaledWt p (Pi.single i (1 : ℝ))) (cost δ a i * d)
      (rename (Prod.map (index a) id) f) := by
  rcases i with i | ⟨b, i⟩
  · simp only [cost, Sum.elim_inl, zero_add]
    apply hx.rename
    rintro ⟨j | j, k⟩ <;>
      simp [scaledWt, wt, Pi.single_apply, index]
    split <;> simp
  · by_cases e : b = a
    · subst b
      simp only [cost, Sum.elim_inr, ↓reduceIte]
      apply (hy i).rename
      rintro ⟨j | j, k⟩ <;> simp [scaledWt, wt, Pi.single_apply, index]
    · simp only [cost, Sum.elim_inr, ite_eq_right e, zero_add]
      apply hx.rename
      rintro ⟨j | j, k⟩ <;> simp [scaledWt, wt, index, Ne.symm e]

variable [Fintype I] [Fintype A]
local notation "J" => (fun a => clearedJacobian Z (N a))
local notation "e" => (2 * Fintype.card I)

private def other (a : A) : MvPolynomial I ℤ :=
  ∏ b ∈ Finset.univ.erase a, J b

private def allJ : MvPolynomial I ℤ :=
  ∏ a, J a

-- Clearing factor complementing the Jacobian contribution.
private def q (a : A) : MvPolynomial σ ℤ :=
  rename inl (other Z N a * Z ^ e)

private lemma others (a : A) :
    allJ Z N = other Z N a * J a :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ a)).symm

section reps
variable {Z N}
variable {m D p : ℕ} [Fact p.Prime] {C δ : ℝ}
local notation "k" => ZMod p
local notation "s" => ((m+1 : ℕ))
local notation "P" => WP σ s k

-- Switch to ambient variables and express compatibility using E/Z.
private lemma uncorrected
    {F : WP I s k} {a : A} (ha : ChartRep Z (N a) δ D F) :
    ∃ f : P,
      (∀ i, Deg (scaledWt p (Pi.single i (1 : ℝ))) (cost δ a i * D) f) ∧
      ∀ (T : Type) [CommRing T] [CharP T p] [Algebra k T] (x y : σ → W p s T),
        IsUnit (W.base (aeval x (rename inl Z))) →
        (∀ i, aeval x (rename inl Z) * y i = aeval x (E Z N i)) →
        waeval x (basePoly p s (q Z N a) ^ D) * waeval (x + y) f =
          waeval x (rename (Prod.map inl id) (basePoly p s (allJ Z N) ^ D * F)) := by
  obtain ⟨f, _, hf₁, hf₂, hf⟩ := ha
  refine ⟨_, rename_cost hf₁ hf₂ a, ?_⟩
  intro T _ _ _ x y hu hy
  rw [aeval_rename] at hu hy
  let v := fun i => (x + y) (inr (a, i))
  have hxy : (x + y) ∘ index a = Sum.elim (x ∘ inl) v := by
    funext j
    cases j with
    | inr => rfl
    | inl i =>
      have h0 : y (inl i) = 0 := ((W.isUnit_iff _).mpr hu).mul_left_cancel (by
        rw [hy, E, map_zero, mul_zero])
      exact (show x (inl i) + y (inl i) = x (inl i) by rw [h0, add_zero])
  have he (i) : aeval (x ∘ inl) (N a i) = aeval (x ∘ inl) Z * v i := by
    unfold v
    rw [Pi.add_apply, mul_add, hy, E, map_sub, map_mul, aeval_X,
      aeval_rename, aeval_rename, add_sub_cancel]
  rw [waeval_rename, hxy, waeval_rename, others Z N a]
  simp only [map_mul, map_pow, waeval_basePoly, q, aeval_rename, mul_pow]
  rw [← pow_mul, mul_assoc, hf T _ _ hu he, ← mul_assoc]

-- Truncate the rational correction; the jet weight threshold is ρ * D.
private lemma witness
    (hZ : Deg 1 C Z)
    (hJ : Deg 1 C (allJ Z N))
    (hE : ∀ i, Deg 1 C (E Z N i))
    {ρ : ℝ} (hsmall : (⌊ρ * D⌋₊ : ℝ) * (s * C) ≤ δ * D)
    (hZ0 : basePoly p s Z ≠ 0)
    (hJ0 : basePoly p s (allJ Z N) ≠ 0)
    (hpoly : HasChartPoly Z N δ m D p) :
    ∃ Ψ : WP I s k, Ψ ≠ 0 ∧
      Deg (wt p) ((δ + C + (Fintype.card I + 1)) * D) Ψ ∧
      JetObstruction.Reps (pts Z N p) (q Z N) (cost (δ + δ)) D ρ
        (rename (Prod.map inl id) Ψ) := by
  obtain ⟨F, hF0, hF, reps⟩ := hpoly
  let b := ρ * D
  let Ψ := basePoly p s Z ^ (s * ⌊b⌋₊) * (basePoly p s (allJ Z N) ^ D * F)
  refine ⟨Ψ, mul_ne_zero (pow_ne_zero _ hZ0) (mul_ne_zero (pow_ne_zero _ hJ0) hF0), ?_, ?_⟩
  · refine (((deg_basePoly hZ).pow _).mul (((deg_basePoly hJ).pow _).mul hF)).mono ?_
    rw [Nat.cast_mul]
    linear_combination hsmall
  intro a
  obtain ⟨f, hf, heq⟩ := uncorrected (reps a)
  obtain ⟨R, hR, hj⟩ := retract (hZ.rename (j := inl) fun _ => le_rfl) hE heq b
  refine ⟨R, fun i => ?_, fun ξ hξ => ?_⟩
  · have h1 : (Pi.single i 1 : σ → ℝ) ≤ 1 := by
      intro j; simp only [Pi.one_apply, Pi.single_apply]; split <;> simp
    refine (hR _ (Pi.single_nonneg.mpr zero_le_one) h1 _ (hf i)).mono ?_
    unfold cost
    linear_combination hsmall
  · unfold Ψ
    rw [map_mul, map_pow, rename_basePoly]
    apply hj
    · rw [zEval, map_intCast, eval_rename]
      exact isUnit_iff_ne_zero.mpr hξ.1
    · intro i
      rw [zEval, hξ.2 i, Int.cast_zero]

end reps

private lemma eventually_deg {τ : Type} (g : MvPolynomial τ ℤ) :
    ∀ᶠ C in atTop, Deg 1 C g :=
  (eventually_ge_atTop _).mono fun _ h => (Deg.total g).mono h

-- Choose parameters for witness, supplying the hypothesis for arithmetic transfer.
private lemma supply [Nonempty I] (hrat : RationalCertificate)
    (hZ : Z ≠ 0) (hJ : ∀ a, J a ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (ρ B : ℝ), 10^6 ≤ m+1 ∧ 0 < ρ ∧ 0 < B ∧
      ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
        let D := T * p ^ m
        ∃ Ψ : WP I (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧
          JetObstruction.Reps (pts Z N p) (q Z N) (cost (δ + δ)) D ρ (rename (Prod.map inl id) Ψ) := by
  obtain ⟨m, hm, t, ht, hw⟩ := hrat I A Z N hZ hJ δ hδ (10^6)
  obtain ⟨C, hcZ, hcJ, hcE, hC⟩ := ((eventually_deg Z).and
    ((eventually_deg (allJ Z N)).and ((eventually_all.mpr fun i =>
      eventually_deg (E Z N i)).and (eventually_gt_atTop 0)))).exists
  let s := m + 1
  have hs : 0 < s := Nat.succ_pos _
  let ρ := δ / (s * C)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hsmall (D : ℕ) : (⌊ρ * D⌋₊ : ℝ) * (s * C) ≤ δ * D := by
    have h : 0 < (s : ℝ) * C := by positivity
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) h.le).trans_eq (by
      rw [mul_right_comm, div_mul_cancel₀ δ h.ne'])
  refine ⟨m, ρ, δ + C + (Fintype.card I + 1), hm.trans (Nat.le_succ _), hρ, by positivity,
    frequently_atTop.mpr fun t' => ?_⟩
  refine ⟨t * (t'+1), (Nat.le_succ t').trans (Nat.le_mul_of_pos_left _ ht), ?_⟩
  have hj : allJ Z N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hJ a
  have hf : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  apply (hf.and_eventually ((hw (t * (t'+1)) (dvd_mul_right ..) (by positivity)).and
    ((eventually_basePoly_ne (m+1) hZ).and (eventually_basePoly_ne (m+1) hj)))).mono
  rintro p ⟨hp, hpw, hpz, hpj⟩
  have h : Fact p.Prime := ⟨hp⟩
  exact ⟨h, witness hcZ hcJ hcE (hsmall _) hpz hpj (hpw h)⟩

/-! ## Computing the charges -/

open JetObstruction Gauge Real

-- Local charge is minus desired Jacobian term, plus two chart-independent
-- contributions: one killed by product formula and one small.
private lemma account
    (ξ : σ → ℤ)
    (hz : eval (ξ ∘ inl) Z ≠ 0)
    (hj : ∀ a, eval (ξ ∘ inl) (J a) ≠ 0)
    (c : Place ℚ → A) (δ : ℝ) :
    (∀ a, eval ξ (q Z N a) ≠ 0) ∧
    mean (fun v =>
      log ((v : Place ℚ).abv (eval (ξ ∘ inl) (J (c v)))) -
      arch v (∑ i, log |(ξ (inr (c v, i)) : ℝ)|)) =
    δ * (∑ i, log (ξ i)) - mean (fun v => charge (q Z N) (cost δ) ξ (c v) v) := by
  let r := eval (ξ ∘ inl) (allJ Z N * Z ^ e)
  have hr : r ≠ 0 := by
    unfold r; rw [map_mul, map_pow, allJ, map_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => hj a) (pow_ne_zero _ hz)
  have hq (a) : eval ξ (q Z N a) * eval (ξ ∘ inl) (J a) = r := by
    unfold q r
    rw [others Z N a, eval_rename, ← map_mul, mul_right_comm]
  have hq0 (a) : eval ξ (q Z N a) ≠ 0 := left_ne_zero_of_mul ((hq a).trans_ne hr)
  refine ⟨hq0, ?_⟩
  have hl (a) : Light (charge (q Z N) (cost δ) ξ a) :=
    (light_log _).add (light_arch _)
  have hc : Light (fun v => charge (q Z N) (cost δ) ξ (c v) v) :=
    light_iff_eventually.mpr
      ((eventually_all.mpr fun a => (hl a).eventually).mono fun v hv => hv (c v))
  have he := (((hasMean_log (r : ℚ)).add (hasMean_arch (δ * ∑ i, log (ξ i)))).sub hc.hasMean).eq
  rw [zero_add] at he
  refine Eq.trans (congrArg _ ?_) he
  funext v
  have hcost (a) : (∑ i, cost δ a i * log (ξ i)) =
      (∑ i, log (ξ (inr (a, i)))) + δ * ∑ i, log (ξ i) := by
    simp only [cost, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, add_left_inj]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp
  simp only [log_abs, abv_place, charge]
  rw [hcost, arch_add, ← hq (c v), Int.cast_mul, map_mul,
    log_mul (v.abv.ne_zero (Int.cast_ne_zero.mpr (hq0 _)))
      (v.abv.ne_zero (Int.cast_ne_zero.mpr (hj _)))]
  abel

/-- Deduce the integer Jacobian criterion from the section construction and
arithmetic transfer. -/
public theorem bound (hrat : RationalCertificate) (hobs : JetObstruction.ArithmeticObstruction) :
    IntegerJacobianBound := by
  intro I A _ _ _ _ _ _ Z N hZ _ hJ ε hε
  let n : ℝ := Fintype.card (I ⊕ (A × I))
  have hn : 0 < 2 * n + 1 := by unfold n; positivity
  let δ := ε / (2 * n + 1)
  have hδ : 0 < δ := div_pos hε hn
  have he : δ * (2 * n + 1) = ε := div_mul_cancel₀ ε hn.ne'
  obtain ⟨m, ρ, B, hm, hρ, hB, hw⟩ := supply Z N hrat hZ hJ δ hδ
  have hc (a : A) (i : I ⊕ (A × I)) : 0 ≤ cost (δ + δ) a i := by
    apply add_nonneg _ (by positivity)
    cases i
    · exact le_rfl
    · rw [Sum.elim_inr]; split <;> simp
  obtain ⟨g, hg, H₀, hbound⟩ := hobs inl Sum.inl_injective (pts Z N) (q Z N)
    (cost (δ + δ)) hc m ρ B hm hρ hB hw δ hδ
  refine ⟨g, H₀, hg, ?_⟩
  intro x y hxg hx0 hy0 hz hj hxy H hH hx hy c
  let ξ := Sum.elim x (Function.uncurry y)
  have hpts : ∀ᶠ p : ℕ in atTop, p.Prime → ξ ∈ pts Z N p := by
    filter_upwards [red_ne hz] with p hp _
    refine ⟨hp, ?_⟩
    rintro (i | ⟨a, i⟩)
    · rw [E, map_zero]
    · rw [E, map_sub, map_mul, eval_rename, eval_rename, eval_X, sub_eq_zero]
      exact hxy a i
  have hξ (i) : |(ξ i : ℝ)| ≤ exp H := by
    rcases i with i | ⟨a, i⟩
    · exact hx i
    · exact hy a i
  obtain ⟨hq, heq⟩ := account Z N ξ hz hj c (δ + δ)
  have h := hbound H hH ξ hpts hξ hxg hq c
  have hlog (i) : log (ξ i) ≤ H := by
    have h0 : ξ i ≠ 0 := by
      rcases i with i | ⟨a, i⟩
      · exact hx0 i
      · exact hy0 a i
    rw [← log_abs, log_le_iff_le_exp (by positivity)]
    exact hξ i
  have hsum : (∑ i, log (ξ i)) ≤ n * H := by
    simpa [n] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlog i)
  apply heq.trans_le
  linear_combination (δ + δ) * hsum + h + H * he

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
