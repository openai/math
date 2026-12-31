module

public import OAI.NumberTheory.Langlands.Satake.Lattice

/-!
# The minuscule Hecke sum

Invariance and combinatorial evaluation via triangular representatives.
-/

@[expose] public section

noncomputable section

open Finset

namespace OAI.NumberTheory.Langlands.Satake

open MGL (maxK)

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {A : Type*} {F : MGL n K → A}

/-- Right invariance by the standard maximal compact. -/
def RightK (F : MGL n K → A) : Prop :=
  ∀ g {k}, k ∈ maxK n K → F (g * k) = F g

lemma RightK.eq_of_lattice (hF : RightK F) {g g' : MGL n K}
    (h : colLattice g = colLattice g') : F g = F g' := by
  simpa using (hF g (inv_mul_mem h)).symm

variable [LocalFld K] [AddCommMonoid A]

/-- The unnormalized minuscule Hecke sum. -/
def hecke (r : ℕ) (F : MGL n K → A) : A :=
  ∑ W : Cell n K r, F W.rep

lemma RightK.hecke_left (hF : RightK F) (r : ℕ) {k} (hk : k ∈ maxK n K) :
    hecke r (fun g => F (k * g)) = hecke r F := by
  rw [← MGL.range_fromIntegers] at hk
  obtain ⟨a,rfl⟩ := hk
  refine Fintype.sum_equiv (mover a) _ _ fun W => hF.eq_of_lattice ?_
  rw [colLattice_mul, W.colLattice_rep, Cell.colLattice_rep, lattice_mover]

lemma RightK.triangular_sum (hF : RightK F) (r : ℕ) :
    hecke r F = ∑ᶠ p : Ech n K r, F (triangular p) := by
  let := Fintype.ofFinite (resField K)
  rw [finsum_eq_sum_of_fintype]
  symm
  refine Fintype.sum_equiv param _ _ fun p => hF.eq_of_lattice ?_
  rw [lattice_triangular, Cell.colLattice_rep]

lemma RightK.hecke_eval (hF : RightK F) (r : ℕ) (f : Finset (Fin n) → A)
    (h : ∀ p : Ech n K r, F (triangular p) = f p.1.val) :
    hecke r F = ∑ J ∈ subsets n r, resCard K ^ (pairs J).card • f J := by
  let := Fintype.ofFinite (resField K)
  rw [hF.triangular_sum, finsum_eq_sum_of_fintype, Fintype.sum_sigma, ← sum_attach (subsets n r)]
  simp only [h, sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, resCard,
    Nat.card_eq_fintype_card, attach_eq_univ]

lemma card_cell (n : ℕ) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [LocalFld K] (r : ℕ) :
    Fintype.card (Cell n K r) = ∑ J ∈ subsets n r, resCard K ^ (pairs J).card := by
  have h : RightK (fun _ : MGL n K => (1 : ℕ)) := fun _ _ _ => rfl
  simpa [hecke] using h.hecke_eval r (fun _ => 1) (fun _ => rfl)

private lemma RightK.edge (hF : RightK F) (r : ℕ) (J : Finset (Fin n))
    (h : subsets n r = {J}) (hp : pairs J = ∅) :
    hecke r F = F (step K J) := by
  have : Subsingleton (Cell n K r) := by
    rw [← Fintype.card_le_one_iff_subsingleton, card_cell, h]
    simp [hp]
  let j : subsets n r := ⟨J, by simp [h]⟩
  let W : Cell n K r := coordinate j
  have hu : univ = ({W} : Finset _) := by ext; simp [Subsingleton.elim _ W]
  rw [hecke, hu, sum_singleton]
  exact hF.eq_of_lattice (W.colLattice_rep.trans (lattice_step j).symm)

lemma RightK.hecke_zero (hF : RightK F) : hecke 0 F = F 1 := by
  rw [hF.edge _ ∅ (by simp [subsets]) (by simp [pairs])]
  have : step K (∅ : Finset (Fin n)) = 1 := by
    simp [step]
    exact map_one (MGL.diag (n := n) (R := K))
  rw [this]

lemma RightK.hecke_top (hF : RightK F) :
    hecke n F = F (MGL.scalar (Fin n) (uniformizer K)) := by
  have he : subsets n n = {univ} := by
    simpa [subsets] using powersetCard_self (univ : Finset (Fin n))
  rw [hF.edge _ _ he (by simp [pairs])]
  rw [step]
  simp only [mem_univ, ite_true]
  rfl

lemma card_cell_bound (n : ℕ) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [LocalFld K] (r : ℕ) :
    Fintype.card (Cell n K r) ≤ resCard K ^ (n + n * n) := by
  have hq := one_lt_resCard K
  have hc : (subsets n r).card ≤ resCard K ^ n := calc
    _ ≤ 2 ^ n := by simpa using card_le_univ (subsets n r)
    _ ≤ _ := Nat.pow_le_pow_left hq n
  rw [card_cell, pow_add]
  calc
    _ ≤ ∑ _J ∈ subsets n r, resCard K ^ (n*n) := by
      apply sum_le_sum
      intro J _
      apply Nat.pow_le_pow_right (by omega)
      simpa using card_le_univ (pairs J)
    _ = (subsets n r).card * resCard K ^ (n*n) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

end OAI.NumberTheory.Langlands.Satake
