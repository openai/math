module

public import OAI.NumberTheory.Langlands.Revenue
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Revenue on the one-point mask algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Revenue

variable {C : Ac} [Abel C] [Measured C] {V : C}
variable {K : Set Unit → Sb V} {μ : Set Unit → ℝ}

lemma unit_cases (s : Set Unit) : s = ⊥ ∨ s = Set.univ := by
  by_cases h : () ∈ s
  · exact Or.inr (Set.eq_univ_iff_forall.mpr fun | () => h)
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun | () => h)

lemma unit_mass (h : μ ⊥ = 0) : Mask.Add μ where
  bot := h
  add := by
    intro x y hxy
    rcases unit_cases x with rfl | rfl
    · rw [bot_sup_eq, h, zero_add]
    have hy : y = ⊥ := le_antisymm (hxy le_top le_rfl) bot_le
    rw [hy, sup_bot_eq, h, add_zero]

private lemma unit_bot (h : K ⊥ = ⊤) : len C (K ⊥).quot = 0 := by
  have e := (len C).sb_add_quot (⊤ : Sb V)
  rw [Length.sb_top] at e
  rw [h]
  exact (add_eq_left).mp e

theorem unit_length (h : Revenue K μ) (s : Set Unit) :
    len C (K s).quot = μ s := by
  refine le_antisymm (h.bound _) (le_of_forall_pos_le_add ?_)
  intro ε hε
  obtain ⟨p,hp⟩ := h.attain s ε hε
  have m : Mask.Add (fun i => len C (K i).quot) := unit_mass (unit_bot h.bot)
  exact sub_le_iff_le_add.mp (hp.trans_eq (m.sum_parts p))

theorem of_unit (b : K ⊥ = ⊤) (m : μ ⊥ = 0)
    (e : len C (K Set.univ).quot = μ Set.univ) :
    Revenue K μ := by
  have mass := unit_mass m
  have eq : (fun i => len C (K i).quot) = μ := by
    funext i
    rcases unit_cases i with rfl | rfl
    · exact (unit_bot b).trans m.symm
    · exact e
  refine { bot := b
           anti := ?_
           sup := ?_
           mass := mass
           bound := fun i => (congrFun eq i).le
           attain := ?_ }
  · intro i j h
    rcases unit_cases i with rfl | rfl
    · rw [b]
      exact le_top
    exact (congrArg K (le_antisymm le_top h)).le
  · intro i j
    rcases unit_cases i with rfl | rfl
    · rw [bot_sup_eq, b, top_inf_eq]
    rcases unit_cases j with rfl | rfl
    · rw [sup_bot_eq, b, inf_top_eq]
    · rw [sup_idem, inf_idem]
  · intro i ε pos
    refine ⟨⊤,?_⟩
    rw [eq, mass.sum_parts]
    exact sub_le_self _ pos.le

end OAI.NumberTheory.Langlands.LatticeModifications.Revenue
