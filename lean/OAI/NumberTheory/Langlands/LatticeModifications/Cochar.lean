module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Accum
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel

/-!
# Folded cocharacters

Combinatorics common to the torus lifts of Paper 4 §48 and CM motions of Paper 5.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- Cocharacters for restriction of scalars, in the diagonal apartment.
Step convention: `+e₁` contracts one coordinate (positive = down). -/
abbrev Cochar (n : ℕ) (Emb : Type) := Emb → Fin n → ℤ

namespace Tori

variable {n : ℕ} {Emb Leg : Type}

/-- Shift embedding indices by a permutation. -/
def shift (σ : Equiv.Perm Emb) : Cochar n Emb →+ Cochar n Emb where
  toFun c i := c (σ.symm i)
  map_zero' := rfl
  map_add' _ _ := rfl

variable (η : Leg → Cochar n Emb) (θ : Equiv.Perm Emb)

/-- Steps in a folded order with turn numbers `k`. -/
def fold (k : Leg → ℤ) (i : Leg) : Cochar n Emb :=
  shift (θ ^ k i) (η i)

/-- End displacement convention: relative to base, end vertex moves by `-disp`. -/
def disp [Fintype Leg] (k : Leg → ℤ) : Cochar n Emb :=
  ∑ i, osum (fun t => shift (θ ^ t) (η i)) (k i)

lemma shift_apply (c : Cochar n Emb) (i : Emb) : shift θ c i = c (θ.symm i) := rfl

@[simp] lemma shift_one (c : Cochar n Emb) :
    shift (1 : Equiv.Perm Emb) c = c := rfl

lemma shift_mul (σ : Equiv.Perm Emb) (c : Cochar n Emb) :
    shift (θ * σ) c = shift θ (shift σ c) := rfl

@[simp] lemma fold_zero : fold η θ 0 = η := by
  funext i; simp [fold]

lemma fold_add (k l : Leg → ℤ) : fold η θ (k + l) = fold (fold η θ k) θ l := by
  funext i
  unfold fold
  rw [Pi.add_apply, add_comm, zpow_add, shift_mul]

variable [Fintype Leg]

@[simp] lemma disp_zero : disp η θ 0 = 0 := by
  simp [disp]

lemma disp_add (k l : Leg → ℤ) :
    disp η θ (k + l) = disp η θ k + disp (fold η θ k) θ l := by
  unfold disp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, osum_add]
  congr 2
  funext t
  rw [add_comm, zpow_add, shift_mul, fold]

/-- Closing equation of the reduction of the torus string. -/
lemma shift_disp (k : Leg → ℤ) :
    shift θ (disp η θ k) = disp η θ k + (∑ i, (fold η θ k i - η i)) := by
  unfold disp fold
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  generalize k i = m
  induction m using int_ind with
  | zero => simp
  | succ t =>
    clear k
    rw [osum_add_one, map_add, show θ ^ (t+1) = θ * θ ^ t by rw [add_comm,zpow_add,zpow_one], shift_mul]
    constructor
    · intro h
      rw [eq_sub_iff_add_eq.mpr h]
      abel
    · intro h
      rw [h]
      abel

end OAI.NumberTheory.Langlands.LatticeModifications.Tori
