module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Circuit
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Peak
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.ShiftExists

/-!
# Forcing recurrence through a positive pulse
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open ArithmeticGeometry.Langlands

set_option autoImplicit false

open NumberField Real PNT Filter

public lemma exp_scale (T : ℝ) : exp (T/10000) ≤ scale T := Nat.le_ceil _

public lemma scale_tendsto : Tendsto scale atTop atTop := by
  have t : Tendsto (fun T => exp (T/10000)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [t.eventually (eventually_ge_atTop (n : ℝ))] with T h
  exact_mod_cast h.trans (exp_scale T)

variable {E : Type} [Field E] {t : Nat.Primes → 𝓞 E}

def Light (t : Nat.Primes → 𝓞 E) (σ : E →+* ℂ) (T z δ : ℝ) (h : ℕ) : Prop :=
  ∀ q, primes.L q ∈ Set.Icc ((1-δ)*T) ((1+δ)*T) →
    (∀ τ : E →+* ℂ, ‖τ (t q)‖ ≤ (scale T : ℝ)^h) ∧ |speed σ z (t q)| ≤ scale T

lemma light {σ : E →+* ℂ} {β : ℝ}
    (growth : ∃ b : ℝ, ∀ᶠ q in cofinite, ∀ τ : E →+* ℂ, ‖τ (t q)‖ ≤ exp (b * primes.L q))
    (g : Signal (square t σ) β) :
    ∃ δ > 0, ∃ h, ∀ᶠ T : ℝ in atTop,
      ∀ z : ℝ, 0 < z → z ≤ exp ((1/40000-β)*T) → Light t σ T z δ h := by
  obtain ⟨b, hg⟩ := growth
  let δ := 1/40000/(|β|+1)
  have d : 0 < δ := by unfold δ; positivity
  have d1 : δ < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [abs_nonneg β])
  obtain ⟨h, hh⟩ := exists_nat_gt (20000*|b|)
  have ev := hg.and (g.upper (β+1/40000) (by linarith))
  obtain ⟨X, hx⟩ := ((show Set.Finite _ from ev).image primes.L).bddAbove
  refine ⟨δ,d,h, ?_⟩
  filter_upwards [eventually_ge_atTop 0,
    (tendsto_id.const_mul_atTop (sub_pos.mpr d1)).eventually (eventually_gt_atTop X)]
    with T tp tX z hz he q hq
  have xq := tX.trans_le hq.1
  have good := not_not.mp (fun n => xq.not_ge (hx ⟨q, n, rfl⟩))
  have q2 : primes.L q ≤ 2*T :=
    hq.2.trans (mul_le_mul_of_nonneg_right (by linarith) tp)
  constructor
  · intro τ
    calc
      _ ≤ _ := good.1 τ
      _ ≤ exp (T/10000) ^ h := by
        rw [← exp_nat_mul, exp_le_exp]
        linarith only [mul_le_mul (le_abs_self b) q2 (primes.L_pos q).le (abs_nonneg b),
          mul_le_mul_of_nonneg_right hh.le tp]
      _ ≤ _ := by gcongr; exact exp_scale T
  · unfold speed
    rw [abs_of_nonneg (by positivity)]
    refine le_trans (mul_le_mul he good.2 (sq_nonneg _) (exp_pos _).le) ?_
    refine le_trans ?_ (exp_scale T)
    rw [← exp_add, exp_le_exp]
    have close : |primes.L q - T| ≤ δ*T := abs_le.mpr
      ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have fit : (|β| + 1) * δ = 1/40000 := mul_div_cancel₀ _ (by positivity)
    have mv : β * (primes.L q-T) ≤ (|β|+1) * (δ*T) :=
       (le_abs_self (β * (primes.L q-T))).trans (by
        rw [abs_mul]
        exact mul_le_mul (by linarith : |β| ≤ |β| + 1) close
          (abs_nonneg _) (by positivity))
    rw [← mul_assoc, fit] at mv
    linarith

variable [NumberField E]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {c : Codec E K} {σ : E →+* ℂ}
    {I : Type} [Fintype I] {n d r h : ℕ} {s : Shift d r}
    {T δ L z A D ε β : ℝ} {k : Fin (d+1)}

lemma detect {V : BandID n d → Type} [∀ b, Fintype (V b)]
    {C : Ac.{0}} [Abel C] [Measured C] {X : C} {chart : Chart X V}
    {a : ℕ} {row : Sigma V → I → Word K a}
    (peak : Peak (square t σ) β L ε A T z k)
    (det : s.Detects k (exp (β*L)) A D) (lt : Light t σ T z δ h)
    (polls : Polls L δ T chart fun x B q => row x ⬝ᵥ B = c.red a (t q)) :
    Pulse c σ s D z h (scale T) row chart := by
  intro i
  obtain ⟨J,inst,p,m,b,η,small,graph,edges,test⟩ := polls i
  refine ⟨J,inst,p,η,b,fun x y => t (m x y),small,graph,fun x y hxy => ?_,?_⟩
  · obtain ⟨e,r⟩ := edges x y hxy
    exact ⟨e,(lt _ r).1,(lt _ r).2⟩
  intro v
  choose Q band eq using fun j => test j (v j)
  have avgEq (j) :
      ∑ y, p (site v j) y * speed σ z (t (m (site v j) y)) =
      z * avg (square t σ) (Q j) := by
    rw [← eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [mul_left_comm z]; rfl
  simp_rw [avgEq]
  exact det _
    (fun j => ⟨mul_nonneg peak.pos.le
      (avg_nonneg (w := square t σ) (fun _ => sq_nonneg _) _),
      peak.upper _ _ (band j)⟩)
    (peak.lower _ (band k))

open Polynomial

public theorem recurrence [Normal ℚ E] [SharpPrimeTheorem]
    (pulse : PulseTheorem) (hL : log 2 ≤ L)
    (growth : ∃ b : ℝ, ∀ᶠ q in cofinite, ∀ τ : E →+* ℂ, ‖τ (t q)‖ ≤ exp (b * primes.L q))
    (g : Signal (square t σ) β)
    {q : Polynomial ℤ} (mq : q.Monic)
    (circuits : Circuits c t I L q) :
    ∃ z z' : ℂ, aeval z q = 0 ∧ aeval z' q = 0 ∧ z * z' = exp (β*L) := by
  by_contra bad
  obtain ⟨A, hA, peak⟩ := g.frequent_peak hL (by norm_num : (0:ℝ) < 1/40000)
  obtain ⟨δ, hd, h, lt⟩ := light growth g
  obtain ⟨d, r, k, s, D, hD, comp, det⟩ := detecting_shift q mq (exp_pos _) hA bad
  obtain ⟨n,hn,ε,he,R,hR,forbid⟩ := pulse c σ s I h hD
  have circ := circuits s comp n hn ε δ R he hd hR

  obtain ⟨T,⟨z,p⟩,ltT,circle,req,no⟩ :=
    ((peak d k).and_eventually (lt.and (circ.and (scale_tendsto.eventually forbid)))).exists
  obtain ⟨C,ab,ms,X,V,vf,chart,row,ok,len1,vert,polls⟩ := circle req
  exact no ok len1 chart row vert z (detect p det (ltT z p.pos p.bound) polls)

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
