module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Integral row pivoting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace RowPivot

open Matrix

variable {A K : Type} [CommRing A] [CommRing K] (f : A →+* K)

/-- The valuation-domain property we use. -/
def Total : Prop :=
  ∀ x y : K, (∃ a, x = f a * y) ∨ (∃ a, y = f a * x)

variable (hf : Total f)

include hf in
private lemma two (x y : K) :
    ∃ a b, y + f b * (x + f a * y) = 0 := by
  rcases hf x y with ⟨c,rfl⟩|⟨c,rfl⟩
  · exact ⟨1-c,-1,by rw [map_sub,map_neg,map_one]; ring⟩
  · exact ⟨0,-c,by simp⟩

variable {ι : Type} [DecidableEq ι] [Fintype ι] (M : Matrix ι ι K)

private def Clears (c : Finset ι) (N : Matrix ι ι K) :=
  ∀ i, i ∉ c → ∀ j ∈ c, N i j = 0

private lemma preserve (c : Finset ι) {N : Matrix ι ι K}
    (h : Clears c N) {k l} (hl : l ∉ c) (a : K) :
    Clears c (transvection k l a * N) := by
  intro i hi j hj
  by_cases he : i = k
  · subst i
    rw [transvection_mul_apply_same,h _ hi _ hj,h _ hl _ hj,mul_zero,add_zero]
  · rw [transvection_mul_apply_of_ne _ _ _ _ he,h _ hi _ hj]

private lemma map_transvection (k i : ι) (a : A) :
    f.mapMatrix (transvection k i a) = transvection k i (f a) := by
  rw [transvection,transvection,map_add,map_one]
  congr 1
  ext
  simp [Matrix.single,apply_ite f]

include hf in
private lemma spin (c : Finset ι) :
    ∃ B : Matrix ι ι A, B.det = 1 ∧ Clears c (f.mapMatrix B * M) := by
  induction c using Finset.induction with
  | empty => exact ⟨1, det_one, by simp [Clears]⟩
  | @insert k c hk ih =>
    have step (r : Finset ι) :
        ∃ B : Matrix ι ι A, B.det = 1 ∧ Clears c (f.mapMatrix B * M) ∧
        ∀ i ∈ r, i ∉ insert k c → (f.mapMatrix B * M) i k = 0 := by
      induction r using Finset.induction with
      | empty =>
        obtain ⟨B,hb,hc⟩ := ih
        exact ⟨B,hb,hc,by simp⟩
      | @insert i r hi ih' =>
        obtain ⟨B,hb,hc,hr⟩ := ih'
        by_cases hip : i ∈ insert k c
        · exact ⟨B,hb,hc,fun j hj hj' => hr j
            ((Finset.mem_insert.mp hj).resolve_left (by rintro rfl; contradiction)) hj'⟩
        simp only [Finset.mem_insert,not_or] at hip
        let N := f.mapMatrix B * M
        obtain ⟨a,b,hab⟩ := two f hf (N k k) (N i k)
        refine ⟨transvection i k b * (transvection k i a * B), ?_,?_⟩
        · rw [det_mul,det_mul,hb,det_transvection_of_ne _ _ hip.1,
            det_transvection_of_ne _ _ (Ne.symm hip.1),one_mul,one_mul]
        rw [map_mul,map_mul,map_transvection,map_transvection,mul_assoc,mul_assoc]
        refine ⟨preserve c (preserve c hc hip.2 _) hk _, ?_⟩
        intro j hj hj'
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [transvection_mul_apply_same,transvection_mul_apply_same,
            transvection_mul_apply_of_ne _ _ _ _ hip.1]
          exact hab
        · have hji : j ≠ i := by rintro rfl; contradiction
          have hjk : j ≠ k := by rintro rfl; simp at hj'
          rw [transvection_mul_apply_of_ne _ _ _ _ hji,
            transvection_mul_apply_of_ne _ _ _ _ hjk]
          exact hr j hj hj'
    obtain ⟨B,hb,hc,hr⟩ := step Finset.univ
    refine ⟨B,hb,fun i hi j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hr i (Finset.mem_univ i) hi
    · exact hc i (fun h => hi (Finset.mem_insert.mpr (Or.inr h))) j hj

include hf in
lemma pivot (P : ι → Prop) :
    ∃ B : (Matrix ι ι A)ˣ, (B : Matrix ι ι A).det = 1 ∧
      ∀ i, P i → ∀ j, ¬P j → (f.mapMatrix B.val * M) i j = 0 := by
  classical
  obtain ⟨B,hb,hc⟩ := spin f hf M (Finset.univ.filter fun i => ¬P i)
  have hu : IsUnit B := by rw [isUnit_iff_isUnit_det,hb]; exact isUnit_one
  exact ⟨hu.unit,hb,fun i hi j hj => hc i (by simpa) j (by simpa)⟩

end RowPivot
end OAI.NumberTheory.Langlands.LatticeModifications

