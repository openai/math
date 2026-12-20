module

public import OAI.NumberTheory.ShaFiniteness.Twist.Approx
import OAI.NumberTheory.ShaFiniteness.Green.World
import OAI.NumberTheory.ShaFiniteness.Twist.Fixer

/-!
# Sampling under embeddings
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open scoped BigOperators
namespace OAI.NumberTheory.ShaFiniteness

namespace Seed

variable {K L : Amb} [NumberField K] [NumberField L]
  {p : Nat.Primes} {f f' : Pad p → Prop} {r r' : ℝ}

theorem Often.imp (h : Often K r f) (hr : r' ≤ r) (hf : ∀ e, f e → f' e) :
    Often K r' f' := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s, le_trans (by gcongr) hs, fun e he => hf _ (h e he)⟩

private theorem cardinal {P : FinEmb K p → Prop} [DecidablePred P] :
    r * finrank ℚ K ≤ (Finset.univ.filter P).card ↔
      r ≤ 𝔼 v, if P v then (1 : ℝ) else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    le_div_iff₀ (Nat.cast_pos.mpr finrank_pos), ← Finset.sum_filter]
  simp

theorem Often.mono (h : Often K r f) (hKL : K ≤ L) : Often L r f := by
  classical
  obtain ⟨s,hs,h⟩ := h
  let g := (IntermediateField.inclusion hKL).toRingHom
  refine ⟨Finset.univ.filter (fun v => v.comp g ∈ s), ?_,
    fun e he => h e (Finset.mem_filter.mp he).2⟩
  rw [cardinal, expect_embeddings_restrict g (fun v => if v ∈ s then (1 : ℝ) else 0),
    ← cardinal]
  simpa using hs

/-- If each e admits many successful translates, many embeddings are successful. -/
theorem often_cover
    (hf : ∀ (e : Pad p) (g : AutC), Fixes g K → f e → f (g.trans e))
    {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → AutC)
    (h : ∀ e : Pad p, ∃ s : Finset ι, r * Fintype.card ι ≤ s.card ∧
      ∀ i ∈ s, f ((g i).trans e)) :
    Often K r f := by
  classical
  let P (v : FinEmb K p) := ∀ e : Pad p, padRes K e = v → f e
  have hP (e) (he : f e) : P (padRes K e) := by
    intro d hd
    let t := d.trans e.symm
    have ht : Fixes t K :=
      fun x hx => e.symm_apply_eq.mpr (RingHom.congr_fun hd ⟨x,hx⟩)
    rw [show d = t.trans e by ext; simp [t]]
    exact hf e t ht he
  refine ⟨Finset.univ.filter P, cardinal.mpr ?_,
    fun e he => (Finset.mem_filter.mp he).2 e rfl⟩
  let a (v : FinEmb K p) : ℝ := if P v then 1 else 0
  let F i := K.map (g i).toRingHom.toRatAlgHom
  let L : Amb := ⨆ i, F i
  let j (i : ι) : K →+* L := (IntermediateField.inclusion (le_iSup F i)).toRingHom.comp
    (K.equivMap _).toRingHom
  calc
    r ≤ 𝔼 v : FinEmb L p, 𝔼 i, a (v.comp (j i)) := by
      apply Finset.le_expect Finset.univ_nonempty
      intro v _
      obtain ⟨e,rfl⟩ := padRes_surjective L p v
      obtain ⟨s,hs,h⟩ := h e
      change r ≤ 𝔼 i, if P (padRes K ((g i).trans e)) then (1 : ℝ) else 0
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, le_div_iff₀ (by positivity),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hs.trans (Nat.cast_le.mpr (Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP _ (h i hi)⟩))
    _ = 𝔼 v, a v := by
      rw [Finset.expect_comm]
      simp_rw [expect_embeddings_restrict]
      exact Fintype.expect_const _

end Seed
end OAI.NumberTheory.ShaFiniteness
