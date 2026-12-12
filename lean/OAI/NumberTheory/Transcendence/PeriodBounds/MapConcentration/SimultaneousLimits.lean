module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.Concentration
import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.Rounding
import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.PolynomialMeasure
import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.InverseImages
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# Map concentration, both places

Part of MapConcentration (map concentration). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration

open scoped MvPolynomialNorm
open MvPolynomial

open ReturnBounds Budget Filter
open Real (exp)

private theorem scales {K R : ℝ} (KR : R ≤ K) (sR : 6 ≤ R) (h : ℕ) :
    ∃ (B : Budget) (d n : ℕ),
      B.rate = d * R ∧ d = (h + 1) * n ∧ 0 < n ∧ K ≤ d ∧
      d ≤ B.rate ∧ (6 : ℝ) * d ≤ B 1 ∧ R ^ d ≤ B 1 ∧
      B (-1) * R ≤ exp (-(2 * K)) ∧
      exp (-(2 * K)) ^ ⌈300 * R * (h + 1)⌉₊ ≤ B (-300) := by
  have s : 1 ≤ K := (by linarith : 1 ≤ R).trans KR
  let n := ⌈K⌉₊
  let d := (h + 1) * n
  have e : (d : ℝ) = (h + 1) * n := by simp [d]
  have kd : K ≤ d := (Nat.le_ceil K).trans
    (by exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have six : 6 * (d : ℝ) ≤ d * R := by
    rw [mul_comm]
    gcongr
  let B : Budget := ⟨d * R, by linarith⟩
  have b : B.rate = d * R := rfl
  have p (x : ℝ) : x ≤ exp x := by linarith [Real.add_one_le_exp x]
  refine ⟨B, d, n, b, rfl, by unfold n; positivity, kd, by rw [b]; linarith, ?_, ?_, ?_, ?_⟩
  · rw [B.one, b]
    exact six.trans (p _)
  · rw [B.one, b, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (p _) _
  · refine (mul_le_mul_of_nonneg_left (p R) (B.pos _).le).trans ?_
    rw [val, b, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    linarith
  · rw [← Real.exp_nat_mul, val, b, e, Real.exp_le_exp, mul_neg]
    have np : (n : ℝ) ≤ 2 * K :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
    rw [Int.cast_neg, neg_mul, neg_le_neg_iff]
    norm_num
    calc
      _ = 300 * R * (h + 1 : ℝ) * n := by ring
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) np (by positivity) (by positivity)

private theorem stages {B : Budget} {S : ℝ} {d : ℕ} (hd : d ≤ B.rate) (s : 1 ≤ S) :
    ∃ L : ℕ, 0 < L ∧ L ≤ 6 * S ∧ B (4 - L) ≤ exp (-(d * S)) := by
  refine ⟨⌈S⌉₊ + 4, by positivity, ?_, ?_⟩
  · push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ S by positivity)]
  · rw [val, Real.exp_le_exp]
    push_cast
    linarith [mul_le_mul hd (Nat.le_ceil S) (by positivity) (by linarith)]

variable {ι : Type} [Fintype ι]

local notation "h" => Fintype.card ι

private theorem loss (D : ℕ) {R : ℝ} (hR : 6 ≤ R) :
    ∃ M : ℝ, 0 < M ∧
    ∀ {B : Budget} {S : ℝ} {n d L m : ℕ},
      B.rate = d * R → d = (h + 1) * n → 0 < n → 1 ≤ S → L ≤ 6 * S →
      (n : ℝ) ^ (h + 1) ≤ L * (m * (D * B.rate)) →
      ∀ {t : Tree ι}, t.D = 6 * d → (∀ i, B.OK 5000 (t.f i)) →
      0 < m ∧ (t.D : ℝ) ^ Nat.card ι ≤ M * S * m ∧ t.Light M := by
  have p : 0 < R := by linarith
  let W : ℝ := (6 * (h + 1 : ℝ)) ^ h
  let M := W * 6 * D * R * (h + 1)
  refine ⟨max M (5000 * R), lt_of_lt_of_le (by positivity) (le_max_right ..), ?_⟩
  intro B S n d L m b dn pn s ls many t td cheap
  refine ⟨?_, ?_, ?_⟩
  · by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad, Nat.cast_zero, zero_mul, mul_zero] at many
    exact (not_lt_of_ge many) (by positivity)
  · rw [Nat.card_eq_fintype_card, td, dn]
    push_cast
    rw [← mul_assoc, mul_pow]
    refine le_of_mul_le_mul_right ?_ (show 0 < (n : ℝ) by positivity)
    rw [mul_assoc, ← pow_succ]
    have : 0 ≤ B.rate := by linarith [B.large]
    calc
      _ ≤ W * ((6 * S) * (m * (D * B.rate))) := mul_le_mul_of_nonneg_left
          (many.trans (by gcongr)) (by positivity)
      _ = M * S * m * n := by
        rw [b, dn]
        push_cast
        unfold M
        ring
      _ ≤ _ := by gcongr; exact le_max_left ..
  · intro i a
    refine (norm_coeff_le ..).trans ((cheap i).le.trans ?_)
    rw [val, Real.exp_le_exp, b, td]
    push_cast
    rw [mul_comm (d : ℝ), ← mul_assoc]
    exact mul_le_mul (le_max_right ..) (by linarith) (by positivity) (by positivity)

variable {k E G : Type} [NontriviallyNormedField k] [CharZero k] [ProperSpace k]
  [NormedField G] [CompleteSpace G]

private theorem plant [NontriviallyNormedField E]
    [NormedAlgebra k E] [FiniteDimensional k E]
    [Algebra E G] (iso : ∀ c : E, ‖algebraMap E G c‖ = ‖c‖)
    {P : ℝ} (grid : ∀ B : Budget, P ≤ B 1 → ScaledIntegerApprox B k)
    {ξ : ℝ} (hx : ξ ∈ Set.Ioo (0 : ℝ) 1)
    {a : ι → E} (ha : Function.Surjective (aeval (R := k) a))
    {u : ι → G} (eu : algebraMap E G ∘ a = u) :
    Shade u ξ := by
  subst u
  have : ProperSpace E := FiniteDimensional.proper k E
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm E
  obtain ⟨D, pal⟩ := palette E
  obtain ⟨M, -, prep⟩ := measure iso a
  obtain ⟨R, hR, cR, MR, aR⟩ :
      ∃ R, (6 : ℝ) ≤ R ∧ ‖c‖ ≤ R ∧ M ≤ R ∧ ‖a‖ + 1 ≤ R := by
    apply Eventually.exists (f := atTop)
    filter_upwards [eventually_ge_atTop (6 : ℝ), eventually_ge_atTop ‖c‖,
      eventually_ge_atTop M, eventually_ge_atTop (‖a‖ + 1)] with R u v w z using ⟨u,v,w,z⟩
  obtain ⟨j, cost, color⟩ := tint ha ⌈300 * R * (h + 1)⌉₊
  obtain ⟨C, pos, enough⟩ := loss (ι := ι) D hR
  refine ⟨C, pos, ?_⟩
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop P, eventually_ge_atTop cost,
    eventually_ge_atTop (j : ℝ), (tendsto_rpow_atTop hx.1).eventually (eventually_ge_atTop R)]
    with K KR KP Kc Kj slack
  intro ball
  obtain ⟨B, d, n, b, dn, pn, Kd, low, size, pow, zoom0, tiny⟩ := scales KR hR h
  have one : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 6).trans hR
  have s := Real.one_le_rpow (one.trans KR) (sub_nonneg.mpr hx.2.le)
  obtain ⟨L, pL, LS, last⟩ := stages low s
  obtain ⟨r, -, hr, rr⟩ := scalar hc (Real.exp_pos (-(2 * K)))
  have rR := rr.trans (mul_le_mul_of_nonneg_left cR (norm_nonneg _))
  have rp : ‖r‖ ≤ 1 := hr.le.trans (Real.exp_le_one_iff.mpr (by linarith only [one, KR]))
  have pay : K ≤ B 1 := Kd.trans
    ((le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)).trans size)
  have center (i : ι) : ‖a i‖ + 1 ≤ R := (add_le_add (norm_le_pi_norm a i) le_rfl).trans aR
  have st : Stable B a r d :=
    { scalars := B.scalars hc (cR.trans (KR.trans pay))
      center := fun i => (le_add_of_nonneg_right zero_le_one).trans
        ((center i).trans (KR.trans pay))
      low := le_of_mul_le_mul_right (zoom0.trans rR) (by positivity)
      high := rp
      pos := dn ▸ Nat.mul_pos (Nat.succ_pos _) pn
      size := by push_cast; exact size }
  have tintOK := color (Nat.cast_le.mp (Kj.trans Kd)) (Kc.trans pay) rp
    ((pow_le_pow_left₀ (norm_nonneg _) hr.le _).trans tiny) one center pow (grid B (KP.trans pay))
  obtain ⟨I, iI, dI, many, fleet⟩ := prep ball st (pal B) dn.ge MR center rR pow low
    (b.trans_le (mul_le_mul_of_nonneg_left slack (Nat.cast_nonneg _))) pL last
  obtain ⟨t, td, cheap, hits⟩ := harvest iso st (graft st tintOK fleet) hr
  obtain ⟨p, count, light⟩ := enough b dn pn s LS many td cheap
  exact ⟨t, _, p, count, light, hits⟩

private theorem grow [NormedAlgebra k G]
    (P : ℝ) (grid : ∀ B : Budget, P ≤ B 1 → ScaledIntegerApprox B k)
    {a : ι → G} (ha : ∀ i, IsAlgebraic k (a i))
    {ξ : ℝ} (hx : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    Shade a ξ := by
  have alg := Set.forall_mem_range.mpr ha
  let F := IntermediateField.adjoin k (Set.range a)
  have : FiniteDimensional k F :=
    IntermediateField.finiteDimensional_adjoin fun x e => (alg x e).isIntegral
  let z (i) : F := ⟨a i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  have surj : Function.Surjective (aeval (R := k) z) := by
    intro x
    have e : (x : G) ∈ (IntermediateField.adjoin k (Set.range a)).toSubalgebra := x.property
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic alg,
      Algebra.adjoin_range_eq_range_aeval] at e
    obtain ⟨p, hp⟩ := e
    exact ⟨p, Subtype.ext ((DFunLike.congr_fun (comp_aeval z F.val) p).trans hp)⟩
  refine plant (G := G) (k := k) (ι := ι) (E := F) (a := z) (u := a) ?_ grid hx ?_ ?_
  · exact fun _ => rfl
  · exact surj
  · rfl

public theorem ComplexMapConcentration.of_prerequisites : ComplexMapConcentration :=
  fun _ _ _ _ hx => grow (k := ℝ) 0 (fun B _ => scaledIntegerApprox_real B)
    (fun _ => Algebra.IsAlgebraic.isAlgebraic _) hx

public theorem PadicMapConcentration.of_prerequisites : PadicMapConcentration :=
  fun p _ _ _ _ ha _ hx => grow p (fun B => scaledIntegerApprox_padic B p) ha hx

end OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration
