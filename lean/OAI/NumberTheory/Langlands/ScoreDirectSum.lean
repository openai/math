module

public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.Length.LengthBipro
public import OAI.NumberTheory.Langlands.Score.PiScore
public import OAI.NumberTheory.Langlands.Normalized
import OAI.NumberTheory.Langlands.Score.PiPairLaw
import OAI.NumberTheory.Langlands.PiScoreSpace
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Direct sum of scores on objects

`Score.direct` builds a score on a biproduct; finite sums of the
summands' laws and statistics. Normalized versions use weights
proportional to length (statements work even for zero objects).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory

/-! ### Recovering extensive statistics -/

namespace Score

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (F G : Score L)

private theorem rescaleMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {a : ℝ} (ha : μ.real Set.univ = a) :
    ENNReal.ofReal a • ENNReal.ofReal (a⁻¹) • μ = μ := by
  rcases (show 0 ≤ a by rw [← ha]; exact measureReal_nonneg).eq_or_lt with h|h
  · have z : μ = 0 := Measure.measure_univ_eq_zero.mp
      ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp (ha.trans h.symm))
    simp [z]
  rw [smul_smul, ← ENNReal.ofReal_mul h.le, mul_inv_cancel₀ h.ne',
    ENNReal.ofReal_one, one_smul]

theorem rk_smul_nlaw : ENNReal.ofReal (rk (⊤ : L)) • F.nlaw = F.law :=
  rescaleMeasure _ F.law_real_univ

theorem rk_smul_npairLaw :
    ENNReal.ofReal (rk (⊤ : L)) • F.npairLaw G = F.pairLaw G :=
  rescaleMeasure _ (F.pairLaw_real_univ G)

theorem rk_mul_nmean : rk (⊤ : L) * F.nmean = F.mean := by
  rw [nmean_eq_integral, mean, ← rk_smul_nlaw, integral_smul_measure,
    ENNReal.toReal_ofReal (rk_nonneg _), smul_eq_mul]

theorem rk_mul_npair : rk (⊤ : L) * F.npair G = F.pair G := by
  rw [npair_eq_integral, pair, ← rk_smul_npairLaw, integral_smul_measure,
    ENNReal.toReal_ofReal (rk_nonneg _), smul_eq_mul]

theorem rk_mul_nd1 : rk (⊤ : L) * F.nd1 G = F.d1 G := by
  rw [nd1_eq_integral, d1, ← rk_smul_npairLaw, integral_smul_measure,
    ENNReal.toReal_ofReal (rk_nonneg _), smul_eq_mul]

theorem rk_mul_nd2_sq : rk (⊤ : L) * F.nd2 G ^ 2 = F.d2 G ^ 2 := by
  rw [nd2_sq_eq_integral, d2_sq_eq_integral, ← rk_smul_npairLaw, integral_smul_measure,
    ENNReal.toReal_ofReal (rk_nonneg _), smul_eq_mul]

end Score

/-! ### Direct sum -/

variable {C : Ac} [Abel C] [Measured C] {I : Type*} {X : I → C}

namespace Sb

open Combinatorics.Langlands

variable [Finite I]

def prodPiHom (X : I → C) : RankHom (∀ i, Sb (X i)) (Sb (bipro X)) where
  toFun := prodPi
  map_sup' := prodPi_sup
  map_inf' := prodPi_inf
  map_top' := prodPi_top _
  map_bot' := prodPi_bot _
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' U := by
    let := Fintype.ofFinite I
    rw [one_mul, rk_pi]
    exact (len C).sb_prodPi U

@[simp] theorem scale_prodPiHom : (prodPiHom X).scale = 1 := rfl

theorem prodPiHom_apply (U : ∀ i, Sb (X i)) : prodPiHom X U = prodPi U := rfl

end Sb

namespace Score

variable [LengthComplete C] (F G : ∀ i, Score (Sb (X i)))

section
variable [Finite I]

def direct : Score (Sb (bipro X)) :=
  (Sb.prodPiHom X).mapScore (pi F)

@[simp] theorem ge_direct (t : ℝ) :
    (direct F).ge t = Sb.prodPi (fun i => (F i).ge t) := rfl

@[simp] theorem gt_direct (t : ℝ) :
    (direct F).gt t = Sb.prodPi (fun i => (F i).gt t) := by
  rw [direct, RankHom.gt_mapScore, gt_pi, Sb.prodPiHom_apply]

@[simp] theorem direct_le_direct : direct F ≤ direct G ↔ ∀ i, F i ≤ G i := by
  rw [direct, direct, RankHom.mapScore_le_mapScore_iff (h := by simp)]
  exact le_iff_coord ..

theorem direct_add : direct (fun i => F i + G i) = direct F + direct G := by
  unfold direct
  rw [← RankHom.mapScore_add]
  exact congrArg _ (coord_ext fun i => by simp)

theorem direct_map (φ : ℝ → ℝ) (h : Monotone φ) :
    direct (fun i => (F i).map φ h) = (direct F).map φ h := by
  unfold direct
  rw [← RankHom.mapScore_map]
  exact congrArg _ (coord_ext fun i => by simp)

theorem direct_scale (a : ℝ) :
    direct (fun i => (F i).scale a) = (direct F).scale a :=
  direct_map ..

@[simp] theorem direct_constant (c : ℝ) :
    direct (X := X) (fun _ => .constant c) = .constant c := by
  unfold direct
  exact (congrArg _ (coord_ext fun i => by simp)).trans
    ((Sb.prodPiHom X).mapScore_constant c)

@[simp] theorem direct_zero : direct (X := X) (fun _ => 0) = 0 :=
  direct_constant 0

@[simp] theorem inRange_direct {a b : ℝ} :
    (direct F).InRange a b ↔ ∀ i, (F i).InRange a b := by
  rw [InRange, ← direct_constant a, ← direct_constant b, direct_le_direct,
    direct_le_direct, ← forall_and]
  rfl

theorem finiteStep_direct (h : ∀ i, (F i).FiniteStep) :
    (direct F).FiniteStep := by
  apply FiniteStep.mapScore
  exact (Set.Finite.pi' (t := fun i => Set.range (F i).ge) h).subset <|
    Set.range_subset_iff.mpr fun t i => Set.mem_range_self (f := (F i).ge) t

@[simp] theorem l1_direct : (direct F).L1 ↔ ∀ i, (F i).L1 :=
  ((Sb.prodPiHom X).l1_mapScore_iff (by simp) _).trans (l1_pi F)

@[simp] theorem l2_direct : (direct F).L2 ↔ ∀ i, (F i).L2 :=
  ((Sb.prodPiHom X).l2_mapScore_iff (by simp) _).trans (l2_pi F)

end

variable [Fintype I]

theorem law_direct : (direct F).law = ∑ i, (F i).law := by
  simpa [direct] using (pi F).law_eq_sum

theorem pairLaw_direct : (direct F).pairLaw (direct G) = ∑ i, (F i).pairLaw (G i) := by
  simpa [direct] using (pi F).pairLaw_eq_sum (pi G)

theorem nlaw_direct :
    (direct F).nlaw = ∑ i, ENNReal.ofReal (len C (X i) / len C (bipro X)) • (F i).nlaw := by
  rw [nlaw, Sb.rk_top, law_direct, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← rk_smul_nlaw, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr ((len C).nonneg _)),
    Sb.rk_top, div_eq_inv_mul]

theorem npairLaw_direct : (direct F).npairLaw (direct G) =
    ∑ i, ENNReal.ofReal (len C (X i) / len C (bipro X)) • (F i).npairLaw (G i) := by
  rw [npairLaw, Sb.rk_top, pairLaw_direct, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← rk_smul_npairLaw, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ((len C).nonneg _)), Sb.rk_top, div_eq_inv_mul]

variable {F G}

theorem mean_direct (hF : ∀ i, (F i).L1) :
    (direct F).mean = ∑ i, (F i).mean := by
  simpa [direct] using mean_eq_sum ((l1_pi F).mpr hF)

theorem pair_direct (hF : ∀ i, (F i).L2) (hG : ∀ i, (G i).L2) :
    (direct F).pair (direct G) = ∑ i, (F i).pair (G i) := by
  simpa [direct] using pair_eq_sum ((l2_pi F).mpr hF) ((l2_pi G).mpr hG)

theorem d1_direct (hF : ∀ i, (F i).L1) (hG : ∀ i, (G i).L1) :
    (direct F).d1 (direct G) = ∑ i, (F i).d1 (G i) := by
  rw [d1, pairLaw_direct]
  refine integral_finsetSum_measure fun i _ => ?_
  rw [← law_pairGrid]
  exact ((((F i).realizes_fst _).integrable (hF i)).sub
    (((F i).realizes_snd _).integrable (hG i))).abs

theorem d2_direct_sq (hF : ∀ i, (F i).L2) (hG : ∀ i, (G i).L2) :
    (direct F).d2 (direct G) ^ 2 = ∑ i, (F i).d2 (G i) ^ 2 := by
  simpa [direct] using d2_sq_eq_sum ((l2_pi F).mpr hF) ((l2_pi G).mpr hG)

theorem nmean_direct (hF : ∀ i, (F i).L1) :
    (direct F).nmean = ∑ i, len C (X i) / len C (bipro X) * (F i).nmean := by
  rw [nmean, mean_direct hF, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← rk_mul_nmean, Sb.rk_top, Sb.rk_top, div_mul_eq_mul_div]

theorem npair_direct (hF : ∀ i, (F i).L2) (hG : ∀ i, (G i).L2) :
    (direct F).npair (direct G) = ∑ i, len C (X i) / len C (bipro X) * (F i).npair (G i) := by
  rw [npair, pair_direct hF hG, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← rk_mul_npair, Sb.rk_top, Sb.rk_top, div_mul_eq_mul_div]

theorem nd1_direct (hF : ∀ i, (F i).L1) (hG : ∀ i, (G i).L1) :
    (direct F).nd1 (direct G) = ∑ i, len C (X i) / len C (bipro X) * (F i).nd1 (G i) := by
  rw [nd1, d1_direct hF hG, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← rk_mul_nd1, Sb.rk_top, Sb.rk_top, div_mul_eq_mul_div]

theorem nd2_direct_sq (hF : ∀ i, (F i).L2) (hG : ∀ i, (G i).L2) :
    (direct F).nd2 (direct G) ^ 2 = ∑ i, len C (X i) / len C (bipro X) * (F i).nd2 (G i) ^ 2 := by
  rw [nd2_sq_eq, d2_direct_sq hF hG, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← rk_mul_nd2_sq, Sb.rk_top, Sb.rk_top, div_mul_eq_mul_div]

end OAI.NumberTheory.Langlands.Score
