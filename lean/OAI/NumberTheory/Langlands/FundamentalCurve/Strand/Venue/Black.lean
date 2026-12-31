module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Ledger.Sting

/-! Pairing exhausts degree on torsion products. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Filter
open scoped _root_.Topology

variable [HaveSpectrum] [B.Valid] [T.Valid] [SlopeTensor B.R] [Grid L] [TotalOnKit B.R]

lemma Ledger.no_rest {r} (P : D.Ledger r) (F : D.Funded)
    (N M) [IsTorsion N] [IsTorsion M] : r (N ⊗ₒ M) = 0 := by
  have s := P.size.toIsTorsionSize
  refine le_antisymm ?_ (s.nonneg _)
  rcases (s.nonneg N).eq_or_lt with h|h
  · obtain ⟨A,q,b,e⟩ := L.H.cover' M
    have : IsBundle A := ⟨b⟩
    rw [s.iso (tBraid ..)]
    exact (Gauge.size_cover s (A := Bundle.of A) e N).trans_eq (by rw [← h,mul_zero])
  obtain ⟨A,q,b,e⟩ := L.H.cover' (N ⊗ₒ M)
  have : IsBundle A := ⟨b⟩
  let C := Bundle.of A
  have k (δ : ℝ) (hd : 0 < δ) : r (N ⊗ₒ M) ≤ (r N + C.rank) * δ := by
    obtain ⟨f,c,a⟩ := P.sting M δ F hd
    obtain ⟨z,_,j⟩ := Point.exists_ratio_le s N h (f.probe M)
    have low := (div_le_iff₀ h).mp (j.trans (a z))
    apply (mul_le_mul_iff_right₀ f.pos).mp
    calc
      f.B.rank * r (N ⊗ₒ M) = r (N ⊗ₒ (M ⊗ₒ f.B.obj)) := by
        rw [f.B.rank_eq_rk, ← s.tensor_right,s.iso (tAssoc ..)]
      _ ≤ r (N ⊗ₒ f.probe M) + r (N ⊗ₒ (M ⊗ₒ f.U.quot)) :=
        Gauge.size_right s (L.H.rightExact_left N (f.short M).exact (f.short M).epic)
      _ ≤ (δ * f.B.rank) * r N + C.rank * (δ * f.B.rank) := by
        refine add_le_add low ?_
        rw [s.iso (tAssoc ..).symm]
        exact (Gauge.size_cover s (A := C) e _).trans
          (mul_le_mul_of_nonneg_left c (by rw [C.rank_eq_rk]; exact L.H.rk_nonneg _))
      _ = _ := by ring
  have t : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using ge_of_tendsto (t.const_mul (r N + C.rank))
    (mem_of_superset self_mem_nhdsWithin k)

lemma Live.solid [EvalPointKit B.R] [Wind L] (P : D.Live) : D.Solid := by
  obtain ⟨r,S⟩ := P.ledger
  refine ⟨S.toBudgeted,P.funded,?_⟩
  intro M N _ _
  have eq := S.no_rest P.funded M N
  rw [S.eqn,S.total_integral,sub_eq_zero] at eq
  rw [eq,ENNReal.ofReal_toReal (S.finite _)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
