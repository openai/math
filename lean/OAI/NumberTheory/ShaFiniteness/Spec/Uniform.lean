module

public import OAI.NumberTheory.ShaFiniteness.Pad.Radius
import OAI.NumberTheory.ShaFiniteness.Adelic.CRT
public import OAI.NumberTheory.RankCircuits.Place.Uniformizer

/-!
# Uniformizer at all the protected primes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits Ram NumberField

variable (K : Amb) [NumberField K] [hG : IsGalois ℚ K]

lemma rad_eq {p} (e : Pad p) : rad K e = padRadius K p := by
  apply le_antisymm
  · obtain ⟨x,hx⟩ := exists_uniform K e
    rw [← hx.norm]
    exact le_padRadius (padRes K e) (hx.norm.trans_lt rad_lt)
  · obtain ⟨x,hx⟩ := exists_uniform_int (padRes K e)
    rw [← hx]
    exact le_rad (le_loc (x : K).property) (hx.trans_lt padRadius_lt)

lemma simultaneous (S : Finset Nat.Primes) :
    ∃ (w : ℂ) (C : ℝ), w ∈ K ∧
      (∀ p (e : Pad p), ‖e w‖ ≤ 1) ∧
      (∀ p ∈ S, ∀ e : Pad p, ‖e w‖ = padRadius K p) ∧
      ∀ g : AutC, ‖g w‖ ≤ C := by
  choose x hx using exists_uniform_all K
  choose n hn using fun p : Nat.Primes =>
    exists_pow_lt_of_lt_one (padRadius_pos (K:=K) (p:=p)) <|
      inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt : (1:ℝ) < p.val)
  obtain ⟨w, hw, hy, hz⟩ := adelic_target K S n (fun p _ => x p)
    (fun p _ e _ => (le_sup_left : K ≤ K ⊔ padQ e) (x p : K).property)
  have h (p) (hp : p ∈ S) (e : Pad p) : ‖e w‖ = padRadius K p := by
    obtain ⟨d,hd,H⟩ := exists_rep K e
    rw [H w w.property, ← hx p (padRes K d)]
    refine cp_norm_eq_of_sub_lt ?_
    rw [hx]
    change ‖d w - d (x p)‖ < _
    rw [← map_sub]
    exact (hw p hp d hd).trans_lt (hn p)
  refine ⟨w, _, w.property, ?_, h, fun g => hz (embC K g).toRingHom⟩
  intro p e
  by_cases hp : p ∈ S
  · exact ((h p hp e).trans_lt padRadius_lt).le
  · exact hy p hp (padRes K e)

end OAI.NumberTheory.ShaFiniteness.Spec
