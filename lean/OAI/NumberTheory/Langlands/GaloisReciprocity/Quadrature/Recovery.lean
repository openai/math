module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Test
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Stretch
import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Sparse
import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Capacity

/-!
# Spacing and sparse recovery

Exact response weights from availability of accurate abstract tests.
Returns schedules working for *all* candidate and true masses.
No requirement of a single table or ensemble across targets.
-/

@[expose] public section

noncomputable section

open Function Matrix
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature

variable {I : Type} [Fintype I]

/-- Target-indexed windows (possibly using different powerings)
select by quadrature and suffice for full recovery. -/
def Recovers {n : I → ℕ} (v : I → I → Circle)
    (shift : ∀ i, Fin (n i) → ℤ) (a : ∀ i, Blend (Fin (n i))) : Prop :=
  (∀ i, Selects (a i).w (shift i) (v i) i) ∧
  ∀ b m : Mass I,
    (∀ i, Accurate ⟨v i,shift i,b,i⟩ (a i) (m.w i)) → b.w = m.w

theorem recovery {n : I → ℕ} {v : I → I → Circle}
    {shift : ∀ i, Fin (n i) → ℤ} {a : ∀ i, Blend (Fin (n i))}
    (sel : ∀ i, Selects (a i).w (shift i) (v i) i) :
    Recovers v shift a := by
  refine ⟨sel,?_⟩
  intro b m good
  have le (i) : b.w i ≤ m.w i :=
    exact_upper (s := ⟨v i,shift i,b,i⟩) (a := a i) (sel i) (good i)
  funext j
  by_contra ne
  have gap := Finset.sum_lt_sum (fun i _ => le i)
    ⟨j, Finset.mem_univ j, lt_of_le_of_ne (le j) ne⟩
  rw [b.sum,m.sum] at gap
  exact lt_irrefl _ gap

variable {u : I → Circle}


/-- One progression. -/
theorem recovery_spacing (inj : Injective u) :
    ∃ k, 0 < k ∧ Injective (stretch u k) ∧
      ∃ a : Blend (Fin (commonCount (Fintype.card I))),
        Recovers (fun _ => stretch u k) (fun _ => consecutive) (fun _ => a) := by
  obtain ⟨k,p,j,a,sel⟩ := spacing_common inj
  exact ⟨k,p,j,a,recovery sel⟩

/-- One progression per target. -/
theorem recovery_spacing_each (inj : Injective u) :
    ∃ k : I → ℕ, (∀ i, 0 < k i) ∧ (∀ i, Injective (stretch u (k i))) ∧
      ∃ a : I → Blend (Fin (targetCount (Fintype.card I))),
        Recovers (fun i => stretch u (k i)) (fun _ => consecutive) a := by
  choose k p j ex using spacing_target inj
  choose a sel using ex
  exact ⟨k,p,j,a,recovery sel⟩

theorem recovery_sparse (inj : Injective u) :
    ∃ n ≤ Fintype.card I * (Fintype.card I - 1) + 1,
      ∃ (d : Fin n → ℕ) (a : Blend (Fin n)), Injective d ∧
        Recovers (fun _ => u) (fun _ j => d j) (fun _ => a) := by
  obtain ⟨n,size,d,a,j,sel⟩ := sparse_common inj
  exact ⟨n,size,d,a,j,recovery sel⟩


theorem recovery_sparse_each (inj : Injective u) :
    ∃ n : I → ℕ, (∀ i, n i ≤ 2 * (Fintype.card I - 1) + 1) ∧
      ∃ (d : ∀ i, Fin (n i) → ℕ) (a : ∀ i, Blend (Fin (n i))),
        (∀ i, Injective (d i)) ∧
        Recovers (fun _ => u) (fun i j => d i j) a := by
  choose n size ex using sparse_target inj
  choose d a j sel using ex
  exact ⟨n,size,d,a,j,recovery sel⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
