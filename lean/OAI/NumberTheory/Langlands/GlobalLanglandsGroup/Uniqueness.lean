module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.BZ.SupportTheory
import OAI.NumberTheory.Langlands.BZ.RankOne

/-! # Independence by local converse -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open BZ FiniteRS

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- loc:converse (for a fixed ψ). -/
@[expose] public def LocalConverse (ψ : AddCharacter K) : Prop :=
  ∀ (π σ : Irr K), 1 < π.rank → σ.rank = π.rank →
    Cuspidal π.rep → Cuspidal σ.rep →
    (∀ τ : Irr K, τ.rank = π.rank - 1 → τ.Generic →
      pairGamma ψ π τ = pairGamma ψ σ τ) →
    π = σ

variable [ScRec.Formal K] {r s : ScRec K} {ψ : AddCharacter K}

lemma gamma_agree (hr : r.Good) (hs : s.Good)
    (hψ : ψ ≠ 1) (σ σ' τ : UPCusp K)
    (e : r.equiv σ = s.equiv σ') (h : r.equiv τ = s.equiv τ) :
    pairGamma ψ τ.toIrr σ.toIrr = pairGamma ψ τ.toIrr σ'.toIrr := by
  rw [pairGamma_eq, pairGamma_eq, ← hr _ hψ, ← hs _ hψ]
  have R := ScRec.Formal.isRec r
  have S := ScRec.Formal.isRec s
  rw [← R.L, ← R.L, ← S.L, ← S.L]
  simp only [R.dual, S.dual, ScRec.Formal.usc, e, h]

/-- Uniqueness of ScRec matching pair ε. -/
public theorem ScRec.Good.unique [SupportTheory K] [Factors K] (hr : r.Good) (hs : s.Good)
    (hψ : ψ ≠ 1) (hc : LocalConverse ψ) : r = s := by
  refine ScRec.ext fun σ => ?_
  induction n : σ.rank using Nat.strong_induction_on generalizing σ with
  | h k ih =>
    obtain ⟨σ', e⟩ := s.equiv.surjective (r.equiv σ)
    rw [← e]
    refine congrArg _ (UPCusp.ext ?_)
    have rk : σ'.rank = σ.rank := by rw [← s.dim, e, r.dim]
    by_cases hn : σ.rank = 1
    · have R := ScRec.Formal.isRec r
      have S := ScRec.Formal.isRec s
      apply S.bijective.injective
      rw [ScRec.Formal.usc s σ', e, ← ScRec.Formal.usc r σ,
        ← Irr.ofChar_central hn, R.ofChar, S.ofChar]
    · have gt : 1 < σ.rank := lt_of_le_of_ne σ.pos (Ne.symm hn)
      symm
      refine hc _ _ gt rk σ.cuspidal σ'.cuspidal ?_
      intro τ t _
      rw [Factors.symm hψ _ τ, Factors.symm hψ σ'.toIrr,
        Factors.support hψ τ, Factors.support hψ τ σ'.toIrr]
      apply congrArg Multiset.prod
      refine Multiset.map_congr rfl ?_
      intro l hl
      have le : l.base.rank ≤ τ.rank := by
        rw [← τ.sum_support_rank]
        exact Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _
          (Multiset.mem_map.mpr ⟨l, hl, rfl⟩)
      have h := ih l.base.rank (by omega) l.base rfl
      rw [Letter.toIrr, Factors.nu hψ, Factors.nu hψ,
        gamma_agree hr hs hψ _ _ l.base e.symm h]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
