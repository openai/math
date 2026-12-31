module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Decay
public import OAI.NumberTheory.Langlands.PNT.Class

/-! # Primes with prescribed Frobenius -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

open PNT _root_.Filter

open Classical Finset

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [IsGalois F K]

/-- Unramified primes with arithmetic Frobenius in C. -/
def weight (C : Finset Gal(K/F)) (v : FinPlace F) : ℝ :=
  if v.Unram K ∧ ∃ u : FinPlace K, u.restrict (algebraMap F K) = v ∧ u.arFrob F ∈ C then 1 else 0

def Counts (F K : Type) [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] [IsGalois F K] : Prop :=
  ∀ (C : Finset Gal(K/F)), (∀ {x y}, IsConj x y → x ∈ C → y ∈ C) →
    Estimates (ideals F) (weight C) (C.card / Nat.card Gal(K/F))

lemma counts [SharpChebotarev] : Counts F K := by
  intro C hC
  let f (x) : ℝ := if x ∈ C then 1 else 0
  have hs : Samples ∅ f (weight C) := by
    constructor
    · intro v _ hr _ u hu
      simp only [weight, hr, true_and, f]
      congr! 1
      exact ⟨fun ⟨_, he, hm⟩ => hC (FinPlace.isConj_arFrob (he.trans hu.symm)) hm,
        fun h => ⟨u, hu, h⟩⟩
    · intro v
      unfold weight
      split
      · rename_i h
        obtain ⟨_, u, _, hm⟩ := h
        exact .inr ⟨u.arFrob F, ite_eq_left hm⟩
      · left; rfl
  apply estimates
  rw [IsGalois.card_aut_eq_finrank]
  simpa [f, div_eq_inv_mul] using SharpChebotarev.law.samples hs


end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong
