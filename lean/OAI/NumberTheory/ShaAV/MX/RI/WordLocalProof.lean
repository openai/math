module

public import OAI.NumberTheory.ShaAV.MX.RI.WordLocalKit
public import OAI.NumberTheory.ShaAV.Disc.Defs
public import OAI.NumberTheory.ShaAV.Metric.API
public import OAI.NumberTheory.ShaAV.NN.Theory
import OAI.NumberTheory.ShaAV.Taylor.Good
import OAI.NumberTheory.ShaAV.Taylor.Pair
import OAI.NumberTheory.ShaAV.MX.RI.Words

/-!
# Right inverses for local word evaluation

At a good place and in *any* peak frame we have integral packet
interpolation. The word matrix requires a particular choice of denominator
instead of the frame coordinate. Under the peak hypothesis on the denominator,
changing frame this way multiplies evaluation by a power of an integral unit,
hence surjectivity is preserved over the valuation ring. Passing from homogeneous
polynomials to words gives a right inverse there.
-/

namespace SAV.Packet.Frame

open OAI.NumberTheory.RankCircuits.EC MvPowerSeries MX

section
variable [NNData] {X : AV} {q : Nat.Primes} {e : OAI.NumberTheory.ShaFiniteness.Pad q} [Good X e]

/-- Absorb the denominator change by a common integral series unit. -/
private theorem wordSeries_frame (a : Frame X e) (b : X.ι → ℂ)
    (hb : ∀ i, (World.fin e).v (b i) ≤ 1)
    (hp : X.size (.fin e) a.z ≤ (World.fin e).v (b ⬝ᵥ X.coord a.z)) :
    ∃ U : MvPowerSeries (Fin X.g) (ball e), IsUnit U ∧
      ∀ {n} (w : Fin n → X.ι), wordSeries X b a.arc w =
        map (ball e).subtype ((∏ i, a.series (w i)) * U ^ n) := by
  let c (i) : ball e := ⟨b i, mem_ball.mpr (hb i)⟩
  let D := ∑ i, C (c i) * a.series i
  have hD : IsUnit D := by
    have hc : (ball e).subtype D.constantCoeff = b ⬝ᵥ X.aff a.z a.i := by
      simp [D, c, dotProduct, a.constantCoeff_series, a.coe_val]
    refine isUnit_iff_constantCoeff.mpr (ball_unit ?_)
    change 1 ≤ (World.fin e).v ((ball e).subtype D.constantCoeff)
    rw [hc, X.aff_eq_inv_smul, dotProduct_smul, smul_eq_mul, map_mul, map_inv₀, a.peak.eq,
      ← div_eq_inv_mul]
    exact (one_le_div (X.size_pos _ _)).mpr hp
  obtain ⟨U, hU⟩ := hD.exists_left_inv
  refine ⟨U, .of_mul_eq_one _ hU, fun {n} w ↦ ?_⟩
  let k := Ring.inverse (a.arc.coord a.i)
  let d := ∑ i, C (b i) * a.arc.coord i
  have hm : map (ball e).subtype D = d * k := by
    simp only [D, map_sum, map_mul, map_C, a.map_series, PV.Inf.aff, ← mul_assoc, ← Finset.sum_mul]
    rfl
  have h1 : d * (k * map (ball e).subtype U) = 1 := by
    rw [← mul_assoc, ← hm, mul_comm, ← map_mul, hU, map_one]
  have hinv : d⁻¹ = k * map (ball e).subtype U := by
    have h0 := ((IsUnit.of_mul_eq_one _ h1).map constantCoeff).ne_zero
    rw [MvPowerSeries.inv_eq_iff_mul_eq_one h0, mul_comm]
    exact h1
  rw [wordSeries, hinv]
  simp only [map_mul, map_prod, map_pow, a.map_series, PV.Inf.aff, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_assoc, k]

omit [Good X e] in
/-- Evaluation surjectivity over the integral coefficients, on a finite family
of packet elements, gives an integral right inverse to their coefficient matrix. -/
private theorem hasRI_packet {ι : Type*} [Fintype ι] {N : ℕ}
    {W : Matrix (Taylor.idx X.wt N) ι ℂ} (v : ι → Taylor X.wt N (ball e))
    (hv : ∀ i j, W i j = (ball e).subtype ((v j).coeff i.val))
    (hs : ∀ x, ∃ c : ι → ball e, ∑ j, c j • v j = x) :
    HasRI (fun x ↦ (World.fin e).v x ≤ 1) W := by
  refine .of_columns fun t ↦ ?_
  obtain ⟨c, hc⟩ := hs (Taylor.monomial t.val 1)
  refine ⟨fun j ↦ (ball e).subtype (c j), fun j ↦ mem_ball.mp (c j).property, fun i ↦ ?_⟩
  have h : ∑ j, c j * (v j).coeff i.val = if i = t then 1 else 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, Taylor.coeff_monomial i.weight_le,
      Taylor.idx.val_inj] using congrArg (Taylor.coeff i.val) hc
  calc
    _ = (ball e).subtype (∑ j, c j * (v j).coeff i.val) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ ↦ by rw [map_mul, hv, mul_comm])
    _ = _ := by rw [h, apply_ite (ball e).subtype, map_one, map_zero]

/-- Local word interpolation follows from integral packet interpolation. -/
private theorem word_local (a : Frame X e) (b : X.ι → ℂ)
    (hb : ∀ i, (World.fin e).v (b i) ≤ 1)
    (hp : X.size (.fin e) a.z ≤ (World.fin e).v (b ⬝ᵥ X.coord a.z))
    (n N : ℕ)
    (hs : ∀ {m}, N ≤ m * X.e → Spans (ball e) (a.coords N) (m + X.jetSlack + 2)) :
    let W := wordEval X b a.arc n N
    (∀ i j, (World.fin e).v (W i j) ≤ 1) ∧
      (N + (X.jetSlack + 2) * X.e ≤ n * X.e →
        HasRI (fun x ↦ (World.fin e).v x ≤ 1) W) := by
  intro W
  obtain ⟨U, hU, eq⟩ := wordSeries_frame a b hb hp
  let u := Taylor.cut X.wt N (U ^ n)
  let v (w : Fin n → X.ι) := (∏ i, a.coords N (w i)) * u
  have hv (i w) : W i w = (ball e).subtype ((v w).coeff i.val) := by
    unfold v coords u W wordEval
    rw [← map_prod, ← map_mul, Taylor.coeff_cut i.weight_le, Matrix.of_apply, eq, coeff_map]
  constructor
  · intro i w
    rw [hv]
    exact mem_ball.mp (Taylor.coeff i.val (v w)).property
  intro h
  refine hasRI_packet v hv (fun x ↦ ?_)
  have hn : X.jetSlack + 2 ≤ n :=
    (Nat.mul_le_mul_right_iff X.e_pos).mp ((Nat.le_add_left _ _).trans h)
  have hm : N ≤ (n - (X.jetSlack + 2)) * X.e := by
    rw [Nat.sub_mul]
    exact Nat.le_sub_of_add_le h
  have hu : IsUnit u := (hU.pow _).map _
  obtain ⟨y, hy⟩ := hu.exists_left_inv
  obtain ⟨P, hP, he⟩ := hs hm n (by omega) (x * y)
  obtain ⟨c, -, hc⟩ := exists_words (fun _ ↦ True) trivial hP (fun _ ↦ trivial)
  refine ⟨c, ?_⟩
  rw [hc] at he
  simp only [map_sum, map_smul, map_prod, MvPolynomial.aeval_X] at he
  simp only [v, ← smul_mul_assoc, ← Finset.sum_mul, he, mul_assoc, hy, mul_one]

end

public instance wordLocalKit [NNData] [MetricKit] [NNTheory] [DiscKit] : WordLocalKit where
  translated := by
    intro X _ _
    filter_upwards [eventually_good X] with p hp e b z hb hz n N
    have := hp e
    obtain ⟨a, rfl⟩ := exists_frame e z
    exact word_local a b hb hz n N (fun h ↦ a.spans h)

end SAV.Packet.Frame
