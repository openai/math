module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Arrays

/-!
# Finite volume of an envelope
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open Combinatorics.Langlands

open Filter

variable {I : Type} {U : UFrame I} {m : Emolument.Micro U}
  {X : I → Type*} [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, OrderBot (X i)]

/-- On each fixed region each sample is within the per-pose mass scale. -/
def Funded (p : Emolument.Offers m X) : Prop :=
  ∀ t, ∃ C > (0 : ℝ), ∀ᶠ i in U.f, ∀ x ∈ p.band t i,
    gap (p.offer i x) ⊥ ≤ C * m.mass i

def FiniteVolume (m : Emolument.Micro U) (B : ∀ i, X i) : Prop :=
  ∃ K, ∀ᶠ i in U.f, gap (B i) ⊥ ≤ K * m.unit i

variable {p : Emolument.Offers m X}

lemma Funded.sparse (h : Funded p) {s} (hs : p.Sparse s) :
    FiniteVolume m (p.join s) := by
  obtain ⟨t,K,ok⟩ := hs
  obtain ⟨C,hC,ch⟩ := h t
  refine ⟨C*K, ?_⟩
  filter_upwards [ok,ch] with i ok ch
  calc
    _ ≤ ∑ _x ∈ s i, C * m.mass i :=
      (gap_sup_left ..).trans (Finset.sum_le_sum fun x hx => ch x (ok.1 x hx))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left ok.2 hC.le

lemma Funded.envelope (h : Funded p) {B} (e : p.Envelope B) :
    FiniteVolume m B := by
  obtain ⟨s,hs,approach⟩ := e.approaches 1 zero_lt_one
  obtain ⟨K,k⟩ := h.sparse hs
  refine ⟨1+K, ?_⟩
  filter_upwards [approach,k] with i ei ki
  rw [add_mul]
  exact (gap_triangle ..).trans (add_le_add ei ki)

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
