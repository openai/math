module
public import OAI.NumberTheory.ShaAV.Metric.Height

/-!
# Separation and Northcott

The product formula bounds the proximity of distinct points over a
fixed field in terms of their heights. Archimedean packing then gives
finiteness for bounded height.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Real Module

lemma OAI.NumberTheory.ShaFiniteness.WFinite.single_le {K : Amb} [NumberField K] {f : World → ℝ}
    (hf : WFinite f) (hK : Over K f) (h : ∀ w, 0 ≤ f w) (w : World) :
    f w ≤ finrank ℚ K * asum f := by
  have hpos : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [asum_lift hf hK, psum, mul_div_cancel₀ _ hpos.ne', ← hK.lift_place w]
  exact single_le_finsum _ (hf.lift_cofinite hK) (fun _ => h _)

namespace SAV

variable {K : Amb} [NumberField K]

namespace PV

variable (X : PV) {x y : X}

/-- Naive (logarithmic projective) height of an algebraic point. -/
@[expose] def naiveHeight (x : X) : ℝ := asum (fun w => log (X.size w x))

lemma size_le_exp (hx : X.Rat K x) (w : World) :
    X.size w x ≤ exp (finrank ℚ K * X.naiveHeight x) :=
  (log_le_iff_le_exp (X.size_pos ..)).mp
    ((X.wFinite_log_size hx.alg).single_le
      (fun _ _ h => congrArg _ (hx.over_size h))
      (fun _ => log_nonneg (X.one_le_size ..)) w)

lemma chord_separation (hx : X.Rat K x) (hy : X.Rat K y) (hne : x ≠ y) (w : World) :
    exp (-(finrank ℚ K * (X.naiveHeight x + X.naiveHeight y + log 2))) ≤
      X.chord w x y := by
  obtain ⟨i, j, hij⟩ : ∃ i j, X.coord x i * X.coord y j ≠ X.coord x j * X.coord y i := by
    by_contra! h; exact hne (X.ext h)
  let z := X.coord x i * X.coord y j - X.coord x j * X.coord y i
  have hz : z ∈ K := K.sub_mem (K.mul_mem (hx _) (hy _)) (K.mul_mem (hx _) (hy _))
  have hzpos (u : World) : 0 < u.v z := u.v.pos (sub_ne_zero.mpr hij)
  have hminor (u : World) :
      u.v z ≤ X.chord u x y * X.size u x * X.size u y :=
    X.minor_le_chord ..
  let f u := log (X.size u x) + log (X.size u y) + winf (log 2) u - log (u.v z)
  have hf : WFinite f := (((X.wFinite_log_size hx.alg).add
    (X.wFinite_log_size hy.alg)).add (.winf _)).sub (.log_v (le_alg K hz))
  have hfK : Over K f := by
    intro u u' h
    dsimp only [f, winf]
    exact congrArg₂ (· - ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg _ (hx.over_size h)) (congrArg _ (hy.over_size h)))
      (over_wbase _ _ h)) (congrArg _ (over_v hz h))

  have he (u : World) :
      exp (f u) = X.size u x * X.size u y * u.loss 2 / u.v z := by
    have hw : exp (winf (log 2) u) = u.loss 2 := by
      cases u <;> simp [winf, wbase]
      exact exp_log (by norm_num)
    dsimp only [f]
    rw [exp_sub, exp_add, exp_add, exp_log (X.size_pos ..), exp_log (X.size_pos ..),
      hw, exp_log (hzpos u)]
  have hn (u : World) : 0 ≤ f u := by
    rw [← one_le_exp_iff, he]
    mist only [hminor u, hzpos u]
  have hh : asum f = X.naiveHeight x + X.naiveHeight y + log 2 := by
    unfold naiveHeight
    dsimp only [f]
    rw [asum_sub, asum_add, asum_add, asum_winf, asum_log_v (le_alg K hz), sub_zero]
  rw [← hh]
  refine (exp_le_exp.mpr (neg_le_neg (hf.single_le hfK hn w))).trans ?_
  rw [exp_neg, he]
  mist only [hminor w, hzpos w]

lemma northcott_naive (K : Amb) [NumberField K] (B : ℝ) :
    {x | X.Rat K x ∧ X.naiveHeight x ≤ B}.Finite := by
  let s := {x | X.Rat K x ∧ X.naiveHeight x ≤ B}
  have hb : TotallyBounded (X.coord '' s) := by
    refine (isCompact_closedBall 0 (exp (finrank ℚ K * B))).totallyBounded.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← World.sup_one_eq_norm]
    exact (X.size_le_exp hx.1 _).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 (by positivity)))
  let r := exp (-(finrank ℚ K * (B + B + log 2)))
  have hr : 0 < r := exp_pos _
  obtain ⟨t, hts, ht, h⟩ := Metric.finite_approx_of_totallyBounded hb (r/2) (by positivity)
  refine Set.Finite.of_finite_image (ht.subset ?_) X.coord_injective.injOn
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨_, hyt, hd⟩ := Set.mem_iUnion₂.mp (h ⟨x, hx, rfl⟩)
  obtain ⟨y, hy, rfl⟩ := hts hyt
  rcases eq_or_ne x y with rfl | hne
  · exact hyt
  exfalso
  have hlow : r ≤ X.chord (.inf 1) x y := by
    refine le_trans ?_ (X.chord_separation hx.1 hy.1 hne _)
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (by linarith [hx.2, hy.2]) (by positivity)))
  rw [Metric.mem_ball, dist_eq_norm, ← World.sup_one_eq_norm] at hd
  have hu := X.chord_le_sub (.inf 1) x y 1 1
  rw [one_smul, one_smul] at hu
  mist only [hd, hlow, hu]

end PV

namespace AV

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic]

lemma northcott (K : Amb) [NumberField K] (B : ℝ) :
    {x | X.Rat K x ∧ X.height x ≤ B}.Finite := by
  refine (X.northcott_naive K (B + asum (fun w => log (X.slack w)))).subset ?_
  rintro x ⟨hx, h⟩
  refine ⟨hx, ?_⟩
  unfold PV.naiveHeight
  linarith [(abs_le.mp (X.abs_height_sub hx.alg)).1]

end AV
end SAV
