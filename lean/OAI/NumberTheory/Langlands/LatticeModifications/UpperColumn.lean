module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Upper
public import OAI.NumberTheory.Langlands.LatticeModifications.Modify

/-! # Low columns of upper step changes of basis -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]

namespace MatUnit

@[expose] def shaft (g : MatUnit n R) (i : Fin n) : Fin n → R :=
  aut g (Pi.single i 1)

lemma shaft_apply (g : MatUnit n R) (i j : Fin n) : shaft g i j = g.val j i := by
  simp [shaft,aut_apply,Matrix.mulVec,dotProduct,Pi.single_apply]

lemma shaft_mul (g h : MatUnit n R) (i) : shaft (g*h) i = aut g (shaft h i) := by
  simp only [shaft,map_mul]; rfl

lemma shaft_map (f : R →+* S) (g : MatUnit n R) (i) : shaft (map f g) i = f ∘ shaft g i := by
  ext; simp only [shaft_apply,Function.comp_apply]; rfl

end MatUnit
namespace Step

variable (s : Step n E) (x : s.UpperIdx → R)

lemma shaft_upper (j : {j // ¬ s.High s.factor j}) :
    MatUnit.shaft (s.upper x s.factor) j =
      Pi.single (j.val) 1 + ∑ i, x (i,j) • Pi.single i.val 1 := by
  ext k
  rw [MatUnit.shaft_apply]
  change (Gauge.matrix (s.upper x) s.factor) k j = _
  simp only [matrix_upper, Pi.add_apply, Pi.one_apply,Matrix.add_apply,Matrix.one_apply,
    Pi.single_apply,Finset.sum_apply,Pi.smul_apply,off,Matrix.of_apply]

  congr 1
  by_cases h : s.High s.factor k
  · rw [dite_eq_left ⟨h,j.property⟩, Fintype.sum_eq_single ⟨k,h⟩]
    · simp
    · intro i e
      rw [ite_eq_right (fun hf => e (Subtype.ext hf.symm)),smul_zero]
  · rw [dite_eq_right (fun hh => h hh.1)]
    refine (Finset.sum_eq_zero (fun i _ => ?_)).symm
    rw [ite_eq_right (fun (e : k = i.val) => h (e.symm ▸ i.property)), smul_zero]

lemma shaft_mul_upper (g : MatUnit n R) (j : {j // ¬ s.High s.factor j}) :
    MatUnit.shaft (g * s.upper x s.factor) j =
      MatUnit.shaft g j + ∑ i, x (i,j) • MatUnit.shaft g i := by
  rw [MatUnit.shaft_mul,shaft_upper,map_add,map_sum]
  simp only [MatUnit.shaft,map_smul]

lemma card_high_grRank : Nat.card {i // s.High s.factor i} = s.grRank := by
  let I := {i : Fin n // i.val < s.rank}
  let e : I ≃ Fin s.rank :=
    ⟨fun i => ⟨i.val.val,i.property⟩,fun i => ⟨i.castLE s.rank_le,i.isLt⟩,fun _ => rfl,fun _ => rfl⟩
  have hc : Fintype.card I = s.rank := (Fintype.card_congr e).trans (Fintype.card_fin _)
  rw [Nat.card_eq_fintype_card,grRank]
  split
  · refine (Fintype.card_congr ?_).trans hc
    exact .subtypeEquivRight fun i => by simp_all [High]
  · have h : {i // s.High s.factor i} ≃ {i : Fin n // ¬ i.val < s.rank} :=
      .subtypeEquivRight fun i => by simp_all [High]
    rw [Fintype.card_congr h,Fintype.card_subtype_compl,Fintype.card_fin,hc]

end Step
end OAI.NumberTheory.Langlands.LatticeModifications
