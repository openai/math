module

public import OAI.NumberTheory.ShaAV.Seed.Inner.Majority
public import OAI.NumberTheory.ShaAV.Seed.Inner.Patch
public import OAI.NumberTheory.ShaAV.Mark.API
public import OAI.NumberTheory.ShaAV.NN.Theory
import OAI.NumberTheory.ShaAV.Seed.Inner.Arithmetic

/-!
# Forcing a majority orbit

We apply the stable patch construction at the identity with near-maximal
exponents in every variable. The exponents are adjusted by bounded amounts
to secure coprimality conditions, and the constant term is chosen to have
absolute value that of a uniformizer. Thus the roots have coordinate
valuations with pairwise coprime denominators (the exponents), forcing
point fields to have degree at least the product.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter Module
namespace SAV.Inner

variable [NNData] {X : AV}

private theorem choose_near_maximal (hg : 0 < X.g) (B : ℕ) (q : Nat.Primes) :
    ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, C ≤ L →
      ∃ m : ℕ, 0 < m ∧ m + B ≤ L ∧ ∃ n : Fin X.g → ℕ,
        (∀ i, 0 < n i) ∧ (∀ i, ¬ q.val ∣ n i) ∧
        Pairwise (fun i j => (n i).Coprime (n j)) ∧
        (∀ i, n i * X.wt i ≤ m * X.e) ∧ X.e * (L-C)^X.g ≤ ∏ i, n i := by
  obtain ⟨D, hD⟩ := exponents X.factor X.factor_pos q.val q.prop
  refine ⟨B + D + 1, by omega, fun L hL => ⟨L-B, by omega, by omega, ?_⟩⟩
  obtain ⟨n, hp, hu, hc, upper, lower⟩ := hD (L-B) (by omega)
  refine ⟨n, hp, hu, hc, fun i => ?_, ?_⟩
  · rw [← X.factor_mul_wt i, ← mul_assoc, mul_comm (L-B)]
    exact Nat.mul_le_mul_right _ (upper i)
  · calc
      _ = ∏ i, X.factor i * (L - (B+D+1)) := by
        rw [Finset.prod_mul_distrib, X.factor_prod hg, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod fun i _ =>
        le_trans (Nat.mul_le_mul_left _ (by omega)) (lower i)

private theorem high_degree {K H : Amb} [NumberField H]
    (hdef : X.param.Defined K) (hle : K ≤ H) {x : X} (hx : X.Rat H x)
    {n : Fin X.g → ℕ} (cop : Pairwise fun i j => (n i).Coprime (n j))
    (w : World) [Mist.Ultra w.v]
    (c : K) (hc : 0 < w.v c) (hc' : w.v c < 1)
    (gap : ∀ a : K, w.v a < 1 → w.v a ≤ w.v c)
    (root : ∀ i, w.v (X.param.eval x i) ^ n i = w.v c) :
    (∏ i, n i) * finrank ℚ K ≤ finrank ℚ H := by
  letI := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI := FiniteDimensional.right ℚ K H
  rw [← finrank_mul_finrank ℚ K H, mul_comm]
  refine Nat.mul_le_mul_left _ (degree_bound (w.v.comp H.val.toRingHom.injective)
    (fun a b => Mist.Ultra.na (v := w.v) (a : ℂ) (b : ℂ))
    (algebraMap K H c) hc hc' gap n cop (fun i => ?_))
  exact ⟨⟨X.param.eval x i, sum_mem fun j _ =>
    H.mul_mem (hle (hdef i j)) (H.div_mem (hx _) (hx _))⟩, root i⟩

/-- Majority orbit forcing. -/
theorem majorityKit [MetricKit] [DiscKit] [NNTheory] [PatchKit] [Mark.Lifting] [Pads] :
    MajorityKit where
  often X _ _ hg := by
    obtain ⟨B, lift⟩ := Mark.Lifting.solveMarks X hg
    filter_upwards [lift, X.slack.cofinite, X.param.discSlack.cofinite] with q lift hs hd
    obtain ⟨C, hC, hex⟩ := choose_near_maximal hg B q
    refine ⟨C, hC, ?_⟩
    intro K _ hdef e L hL
    let w := World.fin e
    obtain ⟨m, hm, hmL, n, hn, hu, cop, hw, lower⟩ := hex L hL
    have hp := X.param_defined hdef
    have disc : X.param.Disc w 1 := by
      simpa only [w, hd, inv_one] using DiscKit.global_disc (hp.mono (le_alg K)) w
    obtain ⟨j, hj⟩ := X.exists_peak w 0
    obtain ⟨c, hc, hc', gap⟩ := Pads.uniformizer K e
    -- Choose target sections using the prescribed binomial packets.
    choose t ht cov fee jets using fun i : Fin X.g =>
      lift e K hdef m L hm hmL 0 hdef.rat_zero j hj (binomial i (n i) c)
        (coeff_binomial_mem c.property i _) (coeff_binomial_int w hc'.le i _)
    simp only [X.sec_one]
    refine ⟨t, ht, cov, fee, ?_⟩
    intro f hf approx
    -- Uniformizer size guarantees the accuracy needed in the patch lemma.
    have hq : 1 < (q.val : ℝ) := by exact_mod_cast q.prop.one_lt
    have prec : (q.val : ℝ)⁻¹ ^ 2 < w.v c := by
      have hqv : ‖e ((q.val : K) : ℂ)‖ = (q.val : ℝ)⁻¹ := by
        exact_mod_cast World.v_p e
      have := gap q.val (by rw [hqv]; mist only [hq])
      rw [hqv] at this
      exact lt_of_lt_of_le (by mist only [hq]) this
    have bound i x : X.fee 1 L w (f i) x ≤ 1 := by
      have h : X.fee 1 L w (f i - t i) x ≤ 1 := (approx i x).trans (prec.trans hc').le
      have h' : X.fee 1 L w (t i) x ≤ 1 := fee i x
      rw [AV.fee, Pi.sub_apply] at h
      rw [AV.fee] at h' ⊢
      mist only [h, h', X.meter_pos 1 L w x]
    let ρ i := w.v c ^ (n i : ℝ)⁻¹
    have scale i : ρ i ^ n i = w.v c := Real.rpow_inv_natCast_pow hc.le (hn i).ne'
    have R := PatchKit.patch disc (hs e) hj hn (fun i => (World.v_nat_unit e _).mpr (hu i))
      hc hc' (fun i => Real.rpow_pos_of_pos hc _) scale (Nat.mul_pos hm X.e_pos) hw hf ht
      jets bound prec (fun i _ _ => approx i _)

    obtain ⟨x, hroot, hclose⟩ := Set.nonempty_of_ncard_ne_zero
      (R.count.trans_ne (Finset.prod_ne_zero_iff.mpr (fun i _ => (hn i).ne')))
    refine ⟨x, hroot, fun H _ hle hx => (Nat.mul_le_mul_right _ lower).trans
      (high_degree hp hle hx cop w c hc hc' gap ?_)⟩
    intro i
    simpa only [sub_zero] using
      (congrArg (· ^ n i) (R.radius hroot hclose i)).trans (scale i)

end SAV.Inner
