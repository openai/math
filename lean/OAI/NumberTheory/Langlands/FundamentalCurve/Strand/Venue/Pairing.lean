module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Solid

/-! Layer integral form of pairing. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Filter

lemma Heights.total_slope [TraceKit B.R] (P : D.Heights) (x M) :
    D.total x M = ∫⁻ t in Ici 0, ENNReal.ofReal (D.slope x M t) := by
  have cov : Ioi (0:ℝ) = ⋃ n : ℕ, Ioc 0 (n:ℝ) := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => Ioc_subset_Ioi_self)
    intro t h
    obtain ⟨n,k⟩ := exists_nat_ge t
    exact mem_iUnion.mpr ⟨n,h,k⟩
  have d : Monotone (fun n : ℕ => Ioc (0:ℝ) n) :=
    fun _ _ k => Ioc_subset_Ioc_right (Nat.cast_le.mpr k)
  have e (n : ℕ) : (∫⁻ t in Ioc 0 (n:ℝ), ENNReal.ofReal (D.slope x M t))
      = ENNReal.ofReal (D.trace x M n) := by
    rw [P.integral _ _ (Nat.cast_nonneg _),intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
    exact (ofReal_integral_eq_lintegral_ofReal ((P.anti x M).intervalIntegrable ..).1
      (.of_forall (P.nonneg x M))).symm
  rw [← restrict_Ioi_eq_restrict_Ici,cov,setLIntegral_iUnion_of_directed _ d.directed_le]
  simp_rw [e]
  refine le_antisymm ?_ (iSup_le fun _ => D.trace_le ..)
  apply iSup_le
  intro t
  obtain ⟨n,k⟩ := exists_nat_ge t
  exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal ((D.eye x).trace_mono _ k))

lemma Solid.pairing [TraceKit B.R] (P : D.Solid) : D.Pairing where
  eqn M N _ _ := by
    rw [← P.exactCap M N]
    simp_rw [P.total_slope, P.mul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
