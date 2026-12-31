module

public import OAI.NumberTheory.Langlands.SatArrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.Degree.HNSlice

/-!
# Slope strictness

Subbundle and quotient by a tight cut: the HN filtrations are induced.
-/

public section
namespace OAI.NumberTheory.Langlands

open scoped Ac

section

variable {L M : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  (D : Degree L) (E : Degree M)

theorem Degree.hn_of_surjective
    {f : L → M} (mono : Monotone f) (surj : Function.Surjective f)
    (rank : ∀ x, rk (f x) = rk x) (deg : ∀ x, E (f x) = D x)
    (t : ℝ) : f (D.hn.ge t) = E.hn.ge t := by
  obtain ⟨y, hy⟩ := surj (E.hn.ge t)
  have net x : E.net t (f x) = D.net t x := by rw [Degree.net, rank, deg]; rfl
  have h : ↑(D.profit t) ≤ (↑(E.profit t) : EReal) := by
    rw [← D.net_hn_ge, ← net]; exact E.net_le_profit ..
  replace h : (↑(D.profit t) : EReal) = ↑(E.profit t) := h.antisymm <| by
    rw [← E.net_hn_ge, ← hy, net]; exact D.net_le_profit ..
  apply le_antisymm
  · apply IsOpt.le_hn_ge
    rw [Degree.IsOpt, net, D.net_hn_ge, h]
  · rw [← hy]
    apply mono
    apply IsOpt.le_hn_ge
    rw [Degree.IsOpt, ← net, hy, E.net_hn_ge, h]

end

namespace ArithmeticIntersections.Arith.Bundle

variable {R : Arith} [Coherent R] (A B : R.Bundle) {f : Mor A.obj B.obj}

/-- Strictness at a saturated inclusion with tight range. -/
theorem hn_of_tight_range (hf : f.SatMono)
    (ht : B.degree.Tight (A.map B f).range) (t : ℝ) :
    A.hn.ge t = (A.map B f).pull (B.hn.ge t) := by
  have hm := (A.monic_map_iff B f).mpr hf.monic
  apply (show Function.LeftInverse (A.map B f).pull _ from hm.pull_push).injective
  rw [Mor.push_pull]
  let g (x : A.Cut) : RankIcc (bot_le : ⊥ ≤ (A.map B f).range) :=
    ⟨(A.map B f).push x, bot_le, Mor.push_le_range ..⟩
  have H : g (A.hn.ge t) = (B.degree.low ht.ne_bot).hn.ge t := by
    apply Degree.hn_of_surjective
    · exact fun _ _ h => (A.map B f).push_mono h
    · intro y
      refine ⟨(A.map B f).pull y.val, RankIcc.ext ?_⟩
      exact (Mor.push_pull ..).trans (inf_eq_left.mpr y.upper)
    · intro x
      rw [RankIcc.rk_eq, rk_bot, sub_zero]
      exact (len _).sb_push_monic hm x
    · intro x
      rw [Degree.slice_apply, Degree.bot, sub_zero]
      exact A.d_push_sat B hf x
  rw [Degree.hn_low ht, Score.ge_slice] at H
  simpa only [g, RankIcc.val_cut, sup_bot_eq] using congrArg RankIcc.val H

/-- Strictness at a quotient with tight kernel. -/
theorem hn_of_tight_ker (hf : f.Epic)
    (ht : A.degree.Tight (A.map B f).ker) (t : ℝ) :
    B.hn.ge t = (A.map B f).push (A.hn.ge t) := by
  have he := A.epic_map B hf
  apply (show Function.LeftInverse (A.map B f).push _ from he.push_pull).injective
  rw [Mor.pull_push]
  let g (y : B.Cut) : RankIcc (le_top : (A.map B f).ker ≤ ⊤) :=
    ⟨(A.map B f).pull y, Mor.ker_le_pull .., le_top⟩
  have H : g (B.hn.ge t) = (A.degree.high ht.ne_bot).hn.ge t := by
    apply Degree.hn_of_surjective
    · exact fun _ _ h => (A.map B f).pull_mono h
    · intro x
      refine ⟨(A.map B f).push x.val, RankIcc.ext ?_⟩
      exact (Mor.pull_push ..).trans (sup_eq_left.mpr x.lower)
    · intro y
      rw [RankIcc.rk_eq, sub_eq_iff_eq_add]
      simpa only [he.range, inf_top_eq] using! (len _).sb_pull (A.map B f) y
    · intro y
      rw [Degree.slice_apply]
      change A.d ((A.map B f).pull y) - A.d _ = B.d y
      rw [A.d_pull_epi B hf, (A.isSat_ker B f).d_eq, EReal.add_sub_cancel_left]
  rw [Degree.hn_high ht, Score.ge_slice] at H
  simpa only [g, RankIcc.val_cut, inf_top_eq] using congrArg RankIcc.val H

end ArithmeticIntersections.Arith.Bundle
end OAI.NumberTheory.Langlands
