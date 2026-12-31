module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Paying
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.StampLoss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Credible

/-!
# The Gaussian target payment

For a band and eligible ages, `Pays` amounts to comparing credit to the
Gaussian potential times moment per label (and individual charges zero).
The potential is independent of the band itself.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price _root_.MeasureTheory ProbabilityTheory

variable {R : Arith} [R.Coherent] {u : R.Place}
  {K : GField} {p : Nat.Primes}
  {s : Arith.Specialization u} {len : R.C → ℝ}
  {X Y : R.Bundle} {P : Profile K.G → X.Cut} {M : K.G → Score2 Y.Cut}
  {σ : u.Eval → FinPlace K}
  {b r w L : ℝ} {I J H : FBand b}
  {k a : K.G → ℝ} {f : K.G → ℝ → ℝ}

def pot (k : K.G → ℝ) (f : K.G → ℝ → ℝ) : ℝ :=
  ∫ t, graphQuad k (fun i => f i t) ∂gaussianReal 0 1

lemma pot_zero (k : K.G → ℝ) : pot k 0 = 0 := by
  simp only [pot, Pi.zero_apply, show (fun _ : K.G => (0:ℝ)) = 0 from rfl,
    graphQuad_zero, integral_zero]

namespace Eligible

variable (hf : Eligible I w L a f)
include hf

lemma bound_nonneg : 0 ≤ a :=
  fun i => (hf.nonneg i 0).trans (hf.le i 0)

lemma bounds (t) : (fun i => f i t) ∈ Set.Icc 0 a :=
  ⟨fun i => hf.nonneg i t, fun i => hf.le i t⟩

lemma coat_mass : (coat I a).mass ≤ w := by
  rw [coat, Profile.mass_sum]
  exact hf.mass

lemma fits : FitsTuple w (stamps I a) :=
  stamps_fits hf.coat_mass

lemma piece_le (h : IsSlots X r w P) (i) :
    pieces X Y P I f M i ≤ (Sb.pair _ _).left (P (stamps I a i)) :=
  IndepPair.wound_le_left (Sb.pair X.gen Y.gen) _
    (fun t => h.mono (monotone_stamp I i (hf.le i t)))

lemma L_nonneg : 0 ≤ L := by
  simpa using le_trans
    (mul_nonneg I.upper_pos.le (sub_nonneg.mpr (hf.mono 1 zero_le_one)))
    (hf.lip 1 zero_le_one)

lemma subband (h : J ≤ I) : Eligible J w L a f :=
  { hf with
    mass := (Finset.sum_le_sum fun _ _ =>
      Profile.mass_le_mass (stamp_le_stamp h le_rfl)).trans hf.mass
    lip := fun i _ _ ht =>
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h.2)
        (sub_nonneg.mpr (hf.mono i ht))).trans (hf.lip i ht) }

lemma lipschitz (i) :
    LipschitzWith (Real.toNNReal (L / I.upper)) (f i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  wlog h : y ≤ x generalizing x y
  · rw [dist_comm x y, dist_comm]
    exact this _ _ (le_of_not_ge h)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr (hf.mono i h)),
    Real.coe_toNNReal _ (div_nonneg hf.L_nonneg I.upper_pos.le), div_mul_eq_mul_div,
    le_div_iff₀' I.upper_pos]
  exact hf.lip i h

lemma continuous (i) : Continuous (f i) := (hf.lipschitz i).continuous

lemma integrable {φ : (K.G → ℝ) → ℝ} (h : Continuous φ) :
    Integrable (fun t => φ (fun i => f i t)) (gaussianReal 0 1) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := a)).exists_bound_of_continuousOn h.continuousOn
  exact Integrable.of_bound
    (h.comp (continuous_pi hf.continuous)).aestronglyMeasurable C
    (.of_forall fun t => hC _ (hf.bounds t))

lemma pot_eq (k : K.G → ℝ) :
    pot k f =
      (∑ i, ∑ j, (∫ t, f i t * f j t ∂gaussianReal 0 1) * k (i⁻¹ * j)) / 2 := by
  have hi (i j) := (hf.integrable ((continuous_apply i).mul (continuous_apply j))).mul_const
    (k (i⁻¹ * j))
  simp only [pot,graphQuad]
  rw [integral_div, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · simp only [integral_mul_const]
    · exact fun j _ => hi i j
  · exact fun i _ => integrable_finsetSum _ fun j _ => hi i j

omit [R.Coherent] in
lemma pot_mean (hσ : Sectors σ p) :
    pot (meanKernel σ) f = ∫ e, pot (bandKernel (σ e)) f ∂u.law := by
  simp only [hf.pot_eq,meanKernel]
  rw [integral_div, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · exact fun j _ => hσ.integrable fun v =>
        (∫ t, f i t * f j t ∂gaussianReal 0 1) * bandKernel v (i⁻¹ * j)
  · exact fun i _ => hσ.integrable fun v =>
      ∑ j, (∫ t, f i t * f j t ∂gaussianReal 0 1) * bandKernel v (i⁻¹ * j)

lemma pot_change {g : K.G → ℝ → ℝ} (hg : Eligible I w L a g)
    {i : K.G} (hb : ∀ j, j ≠ i → f j = g j) (hk : GraphKernel k) :
    pot k g - pot k f =
      ∫ t, (g i t - f i t) * graphRow k i (fun j => f j t) ∂gaussianReal 0 1 := by
  rw [pot,pot,← integral_sub (hg.integrable (continuous_graphQuad k))
    (hf.integrable (continuous_graphQuad k))]
  exact integral_congr_ae (.of_forall fun t => hk.quad_change fun j hj => congrFun (hb j hj) t)

variable {j : (X.tensor Y).Cut → ℝ}

lemma pays_iff (h : StampLoss s len X r w P I k) :
    Pays X Y P M (s.lossAt len) j I f ↔
    (∀ i, j (pieces X Y P I f M i) = 0) ∧
      r * (I.moment / Nat.card K.G) * pot k f ≤
        s.credit len (X.tensor Y) j (pieces X Y P I f M) := by
  have he (t : ℝ) :
      s.lossAt len X (same X P I fun i => f i t) =
      r * (I.moment / Nat.card K.G) * graphQuad k (fun i => f i t) :=
    h.formula (hf.bounds t).1
      ((Profile.mass_le_mass (coat_le_coat le_rfl (hf.bounds t).2)).trans hf.coat_mass)
  rw [pot, ← integral_const_mul]
  simp only [← he]
  refine ⟨fun ha => ⟨ha.zero, ha.pays⟩, fun ha => ⟨ha.1, ?_, ha.2⟩⟩
  simp only [he]
  exact (hf.integrable (continuous_graphQuad k)).const_mul _

end Eligible

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

