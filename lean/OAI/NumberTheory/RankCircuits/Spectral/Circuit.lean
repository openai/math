module

public import OAI.NumberTheory.RankCircuits.Spectral.Pool

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC Exterior Matrix

variable {E : Env} {J : Job E} {X C I A : Type*}

/-- Gram entry (as a real number). -/
def mass (a : A → Query J C I) (b : C) (i j : I) : ℝ :=
  ∑ᶠ z, ((a z).vec b i : ℝ) * (a z).vec b j

theorem mass_cast [Fintype A] (a : A → Query J C I) (b i j) :
    mass a b i j = (gram (fun z => (a z).vec b) i j : ℝ) := by
  simp [mass,finsum_eq_sum_of_fintype,Exterior.gram_apply]

namespace Pool

theorem mass_double [Fintype A] (a : A → Query J C I) (b i j) :
    mass (double a) b i j = 2 * mass a b i j := by
  simp [mass,finsum_eq_sum_of_fintype,Fintype.sum_prod_type,double,
    Query.reverse,Finset.sum_add_distrib,two_mul]

variable (P : Pool J X C I) [Fintype I]

open Classical in
theorem mass_pairs (k : I → ℕ) (b i j) :
    mass (P.pairs k) b i j = 2 * (if j = i then (k i : ℝ) else 0) := by
  simp [mass,finsum_eq_sum_of_fintype,Fintype.sum_sigma,Fintype.sum_prod_type,pairs,
    peg,Pi.single_apply,apply_ite,two_mul]
  by_cases h : i = j
  · simp [h]
  · simp [h,Ne.symm h]

theorem doubledCircuit [Finite C] [Finite X] (L : I → ℕ) (u : Query J C I)
    (small : ∀ b i, |u.vec b i| ≤ (L i : ℤ)) :
    ∃ a : PackSlots I × Bool → Query J C I, (∃ z, a z = u) ∧
      (∀ z, (a z).rate = u.rate) ∧ (∀ z, (a z).test = u.test ∨ (a z).test = u.reverse.test) ∧
      Pays J.incl P.color (P.lines a) (P.lines (P.pairs (padding L))) ∧
      (∀ b i j, mass a b i j = mass (P.pairs (padding L)) b i j) ∧
      (∀ z b i, (((a z).vec b i : ℝ))^2 ≤ padding L i) := by
  classical
  choose v e diag using fun b => Exterior.circuit L _ (small b)
  let a (z) := { u with vec := fun b => v b z }
  refine ⟨double a, ⟨(.inl false,true),?_⟩, ?_, ?_, P.circuit _ a diag, ?_, ?_⟩
  · simp only [double,a,ite_true,e]
  · intro z; unfold double; split <;> rfl
  · intro z; unfold double; split
    · exact .inl rfl
    · exact .inr rfl
  · intro b i j
    rw [mass_double,mass_cast,mass_pairs]
    change 2 * (gram (v b) i j : ℝ) = _
    rw [diag,diagonal_apply]
    split
    · rename_i h; simp [h]
    · rename_i h; simp [Ne.symm h]
  · intro z b i
    have g := gram_bound (v b) z.1 i
    rw [diag,diagonal_apply_eq] at g
    unfold double; split <;> exact_mod_cast g

end Pool
end OAI.NumberTheory.RankCircuits.Spectral
