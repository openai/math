module

public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.ExceptionalDegree
public import OAI.NumberTheory.Vojta.Unbounded.Four.ExceptionalLocus
import OAI.NumberTheory.Vojta.Unbounded.Four.EvaluationField
import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.Dehomogenization
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

/-!
# The initial exception and the triple estimate for C

* Absolute triple inequality
* Initial estimate outside an equation of bounded degree (apply
  `ComputableExceptionalDegree 3 D` then dehomogenize its form; paper 5798–5812)
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open MvPolynomial

public theorem triple (hb : AbsoluteTriple) : Triple := by
  intro c hc u hu
  obtain ⟨C, h⟩ := hb c hc u hu
  refine ⟨C, fun E _ x hx hn hsum => ?_⟩
  rw [hgt_eq hx, rad_eq hx]
  let y : Fin 3 → E := fun i => ⟨x i, hx i⟩
  apply h E y
  · exact E.val.injective (by rw [map_sum, map_zero]; exact hsum)
  · intro i hi
    exact hn i (by simpa [y] using congrArg Subtype.val hi)

private lemma slice {P : MvPolynomial (Fin 3) ℚ} (hn : P ≠ 0)
    (hp : P.IsHomogeneous P.totalDegree) :
    ∃ q : MvPolynomial (Fin 2) K, q ≠ 0 ∧ q.totalDegree ≤ P.totalDegree ∧
      ∀ x, eval x q = aeval ![1, x 0, x 1] P := by
  obtain ⟨p, pn, pd, pe⟩ := HigherAbc.slice (m := 2) (by decide) hn hp
  let f := algebraMap ℚ K
  refine ⟨map f p, ?_, ?_, ?_⟩
  · intro h
    exact pn (map_injective _ f.injective (h.trans (map_zero _).symm))
  · rw [totalDegree, support_map_of_injective _ f.injective]
    exact pd
  · intro x
    rw [eval_map, ← pe K _ (by simp)]
    have h : ![1, x 0, x 1] ∘ Fin.succ = x := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    rfl

/-- Some admissible exception with computable degree bound. -/
@[expose] public def Initial (D : ℕ → ℕ) : Prop :=
  Computable D ∧
    ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, 1 + 1 / (n : ℝ) ≤ c →
      ∃ p : Poly, p ≠ 0 ∧ p.totalDegree ≤ D n ∧ Estimate c (locus p)ᶜ

public theorem initial {D} (he : ComputableExceptionalDegree 3 D) : Initial D := by
  obtain ⟨hc, h⟩ := he
  refine ⟨hc, fun n hn c hc => ?_⟩
  obtain ⟨P, hPn, hPh, hPd, hP⟩ := h n hn
  obtain ⟨p, pn, pdeg, pe⟩ := slice hPn hPh
  refine ⟨p, pn, pdeg.trans hPd, fun u hu => ?_⟩
  obtain ⟨C, hU⟩ := hP u hu
  refine ⟨C, fun E _ x hx hg hmem => ?_⟩
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_right hc (rad_nonneg E _)) le_rfl)
  rw [hgt_eq hmem, rad_eq hmem]
  let y : Fin 4 → E := fun i => ⟨coords x i, hmem i⟩
  apply hU E y
  · apply E.val.injective
    rw [map_sum, map_zero]
    change ∑ i, coords x i = 0
    simp [Fin.sum_univ_succ, coords]
  · intro i hi
    exact hx i (congrArg Subtype.val hi)
  · intro hz
    apply hg
    refine ⟨hx, ?_⟩
    have hh : ![1, x 0, x 1] = (fun i => E.val ((y ∘ Fin.castSucc) i)) := by
      funext i
      fin_cases i <;> rfl
    rw [pe, hh, ← comp_aeval_apply]
    exact (congrArg E.val hz).trans (map_zero _)

end OAI.NumberTheory.Vojta.Unbounded.Four
