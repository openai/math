module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Spectrum

/-! # HeightEstimates -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

open Curves Places Real

universe u
variable {L : Line ℚ} {A : Cover L} {Z : Type u}
variable {g : ℕ} {b c : ℝ}

open MatrixHeight

variable {μ : Law} {P Q : Vertex A Z}

def PaidSpot (μ : Law) (P : Vertex A Z) (C B : ℝ) : Prop :=
  ∃ h b, Light h ∧ Light b ∧ μ.mean h ≤ C ∧ μ.mean b ≤ B ∧
    ∀ v, Spot v P (h v) (b v)

lemma PaidSpot.trip [Fintype Z] [DecidableEq Z]
    (hp : PaidSpot μ P c b) (hq : PaidSpot μ Q c b) (D M : ℕ) :
    MeanPolyBound μ M (6*(b+b)+100*(D+M)*(c+c)) (trip P Q D M) := by
  obtain ⟨h,a,lh,la,mh,ma,p⟩ := hp
  obtain ⟨i,d,li,ld,mi,md,q⟩ := hq
  refine ⟨(fun v => 6*(a v+d v)+100*(D+M)*(h v+i v)), ?_, ?_, ?_, ?_⟩
  · exact ((la.add ld).const_mul _).add ((lh.add li).const_mul _)
  · intro v
    have := (p v).surcharge; have := (q v).surcharge
    have := (p v).nonneg; have := (q v).nonneg
    positivity
  · rw [mean_add, mean_const_mul, mean_const_mul, mean_add, mean_add]
    gcongr
  · intro v
    exact ((p v).mono (le_add_of_nonneg_right (q v).nonneg)
      (le_add_of_nonneg_right (q v).surcharge)).pays
        ((q v).mono (le_add_of_nonneg_left (p v).nonneg)
          (le_add_of_nonneg_left (p v).surcharge)) D M

lemma log_nat_nn (n : ℕ) : 0 ≤ log (n : ℝ) := by
  obtain rfl|hn := n.eq_zero_or_pos
  · simp
  exact log_nonneg (by exact_mod_cast hn)

lemma height_nat (μ : Law) (n : ℕ) : μ.h n ≤ log n := by
  rw [← one_mul (log _), ← μ.mean_a, ← mean_mul_const]
  refine μ.h_le (LogBoundedOn.a.mul_const (log n))
    (fun v => mul_nonneg v.a_nonneg (log_nat_nn n)) ?_
  intro v
  simpa using v.int_le n

lemma height_nat_inv (μ : Law) (n : ℕ) :
    μ.mean (ht ((n:ℂ)⁻¹)) ≤ log n := (μ.h_inv _).le.trans (height_nat ..)

variable [Cover.SpectralKit]

lemma paidSpot (L : Line ℚ) :
    ∃ C, 1 ≤ C ∧ ∀ A : Cover L,
    ∃ B, 0 ≤ B ∧ ∀ (g : ℕ), A.SplittingBudget g →
      ∀ (μ : Law) (H : ℝ) (Z : Type u) (P : Vertex A Z),
        μ.h P.z ≤ H → μ.h P.slope ≤ H →
        PaidSpot μ P (C*(1+H+log g)) (B*(1+H+log g)) := by
  obtain ⟨r,R⟩ := radius L
  obtain ⟨C,hC,cost⟩ := R.bound
  refine ⟨C+4,by linarith,fun A => ?_⟩
  obtain ⟨e,E,k⟩ := R.uniform (wing A)
  obtain ⟨B,hB,surcharge⟩ := E.bound
  refine ⟨B+2*A.deg, by positivity, ?_⟩
  intro g hg μ H Z P hz hs
  have hH := (μ.h_nonneg P.z).trans hz
  have hn := log_nat_nn g
  refine ⟨(fun v => v.a + ht P.z v + ht P.slope v + (r P.z v + 2*ht ((g:ℂ)⁻¹) v)),
    (fun v => e P.z v + v.a*A.deg + ht ((A.deg:ℂ)⁻¹) v), ?_, ?_, ?_, ?_, ?_⟩
  · exact ((LogBoundedOn.a.add (ht_light _)).add (ht_light _)).add
      ((R.light _).add ((ht_light _).const_mul _))
  · exact ((E.light _).add (LogBoundedOn.a.mul_const _)).add (ht_light _)
  · rw [mean_add, mean_add, mean_add, mean_add, mean_const_mul, μ.mean_a]
    have hc : μ.mean (r P.z) ≤ C * (1+H+log g) :=
      (cost P.z μ).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    change μ.mean (ht P.z) ≤ H at hz
    change μ.mean (ht P.slope) ≤ H at hs
    linarith [height_nat_inv μ g]
  · rw [mean_add, mean_add, mean_mul_const, μ.mean_a]
    have hc : μ.mean (e P.z) ≤ B * (1+H+log g) :=
      (surcharge P.z μ).trans (mul_le_mul_of_nonneg_left (by linarith) hB)
    linarith [(height_nat_inv μ A.deg).trans (log_nat _),
      mul_nonneg (Nat.cast_nonneg A.deg) (add_nonneg hH hn)]
  · intro v
    have := v.a_nonneg; have := ht_nn P.z v; have := ht_nn P.slope v
    have := R.nonneg P.z v; have := ht_nn ((g:ℂ)⁻¹) v
    have := E.nonneg P.z v; have := mul_nonneg v.a_nonneg (Nat.cast_nonneg A.deg)
    have := ht_nn ((A.deg:ℂ)⁻¹) v
    constructor
    · linarith
    · exact (show v.abv P.z ≤ exp (ht P.z v) from v.le_exp_max_log _).trans
        (exp_le_exp.mpr (by linarith))
    · exact (show v.abv P.slope ≤ exp (ht P.slope v) from v.le_exp_max_log _).trans
        (exp_le_exp.mpr (by linarith))
    · intro i x n
      refine (place_cauchy hg v (fun _ h => R.ordinary P.toPoint.good h)
        (fun y h => k _ v y P.toPoint.good h i) x n).trans ?_
      exact exp_le_exp.mpr (add_le_add (by linarith)
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)))
    · linarith
    · exact (le_max_left ..).trans (le_add_of_nonneg_left (by linarith))

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves Build
universe u

theorem HeightEstimates.of_estimates [Cover.SpectralKit] : HeightEstimates.{u} where
  mirror _ := Build.mirror
  height L := by
    obtain ⟨C,hC,k⟩ := paidSpot.{u} L
    refine ⟨200*C, by linarith, fun A _ => ?_⟩
    obtain ⟨B,hB,l⟩ := k A
    refine ⟨12*B,by positivity,?_⟩
    intro g hg μ H Z _ _ P Q hp hp' hq hq' D M
    specialize l g hg μ H Z
    exact ((l P hp hp').trip (l Q hq hq') D M).mono le_rfl (le_of_eq (by ring))

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
