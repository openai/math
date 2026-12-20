module

public import OAI.NumberTheory.ShaFiniteness.Pad.Defs
public import OAI.NumberTheory.RankCircuits.EC.Disk
import OAI.NumberTheory.RankCircuits.EC.Sampling
import OAI.NumberTheory.ShaFiniteness.Section.Balance

/-!
# Grid proximity
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness

variable {E : Geo} {p : Nat.Primes} {e : Pad p} {n : ℕ}

/-- At good reduction, proximity after multiplication implies proximity
to a grid point. Uses the root factorization applied to pulled-back sigma. -/
lemma near_grid (hp : E.Good p) {P : Pt} (h : E.rho (.fin e) (n • P) < 1) :
    ∃ τ ∈ grid n, E.rho (.fin e) (P - τ) < 1 := by
  by_cases hn : n = 0
  · exact ⟨P, by simp [mem_grid,hn], by simp⟩
  have : NeZero n := ⟨hn⟩
  obtain ⟨D,-,-,hex⟩ := delta_distribution E n
  specialize hex (.fin e)
  simp_rw [E.delta_good e hp] at hex
  have hc' : 1 ≤ exp (D (.fin e)) := by
    obtain ⟨Q, hQ, hx⟩ := E.T.x_surj 0
    have h1 := hex (DivisibleBy.div Q n)
    rw [DivisibleBy.div_cancel Q hn, (E.rho_eq_one ..).mpr ⟨hQ, by simp [hx]⟩] at h1
    rw [h1]
    exact mul_le_of_le_one_right (exp_pos _).le
      (Finset.prod_le_one₀ (fun _ _ => E.rho_nonneg ..) (fun _ _ => E.rho_le_one ..))
  by_contra! hn
  exact h.not_ge (by
    rw [hex]
    exact one_le_mul_of_one_le_of_one_le hc' (Finset.one_le_prod₀ (fun i _ => hn _ i.property)))

/-- A large prime-to-p grid can avoid a finite set. -/
lemma grid_far (hp : E.Good p) (hn : (World.fin e).v (n : ℂ) = 1)
    {ι : Type*} [Fintype ι] (P : ι → Pt) (h : Fintype.card ι < n^2) :
    ∃ Q ∈ grid n, ∀ i, E.rho (.fin e) (Q - P i) = 1 := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  obtain ⟨Q,hQ⟩ := E.avoidance (.fin e) (fun i : Grid n => (i:Pt)) le_rfl
    (fun i j ne => by simp [E.grid_sep _ hn i j ne]) P (by rwa [Grid.card])
  simp only [E.slack_good e hp, E.delta_good e hp, one_pow, mul_one] at hQ
  exact ⟨Q,Q.property,fun i => (E.rho_le_one ..).antisymm (hQ i)⟩

end OAI.NumberTheory.ShaFiniteness
