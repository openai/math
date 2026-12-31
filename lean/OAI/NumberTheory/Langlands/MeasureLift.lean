module

public import OAI.NumberTheory.Langlands.MeasureDefs

/-!
# Mass and cost under surjective reindexing of group labels
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

lemma tsum_comp_mul_card (f : H →* G) (hf : Function.Surjective f) (p : G → ℝ) :
    (∑' h, p (f h)) * Nat.card G = (∑' g, p g) * Nat.card H := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, tsum_fintype, tsum_fintype]
  have left (g : G) : ∑ h, p (g * f h) = ∑ h, p (f h) := by
    obtain ⟨k, rfl⟩ := hf g
    simp only [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft k) (fun h => p (f h))
  have right (h : H) : ∑ g, p (g * f h) = ∑ g, p g :=
    Equiv.sum_comp (Equiv.mulRight (f h)) p
  have both : ∑ g, ∑ h, p (g * f h) = ∑ h, ∑ g, p (g * f h) := Finset.sum_comm
  simp only [left, right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at both
  exact (mul_comm ..).trans (both.trans (mul_comm ..))

lemma StepProfile.mass_comap_mul_card (x : StepProfile G)
    (f : H →* G) (hf : Function.Surjective f) :
    (x.comap f).mass * Nat.card G = x.mass * Nat.card H :=
  tsum_comp_mul_card f hf (fun g => ∫ s, x s g)

lemma Band.mass_comap_mul_card (J : Band G)
    (f : H →* G) (hf : Function.Surjective f) :
    (J.comap f).mass * Nat.card G = J.mass * Nat.card H :=
  (J.profile 1).mass_comap_mul_card f hf

lemma StepProfile.cost_comap_mul_card (x : StepProfile G)
    (f : H →* G) (hf : Function.Surjective f) :
    (x.comap f).cost * Nat.card G = x.cost * Nat.card H :=
  tsum_comp_mul_card f hf (fun g => ∫ s, x s g * Real.exp s)

lemma Band.cost_comap_mul_card (J : Band G)
    (f : H →* G) (hf : Function.Surjective f) :
    (J.comap f).cost * Nat.card G = J.cost * Nat.card H :=
  (J.profile 1).cost_comap_mul_card f hf

end OAI.NumberTheory.Langlands
