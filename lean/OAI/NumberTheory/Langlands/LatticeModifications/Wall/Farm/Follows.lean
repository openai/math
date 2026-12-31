module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Tracer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop

/-! Continuous variation of the ledger. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm

open AG

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} {M : Farm O}

/-- A family of crops has a common chart of row indices and readings,
with mass per row continuous-linear in the balanced trace. -/
def Follows (D : Setting R) (C : D.Trace → M.Crop) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (row : J → M.param.Touch)
    (g : List (EPicR M.special.gd) → J → LocallyConstant D.Stone ℝ),
      ∀ ν, D.Balanced ν → ∃ e : J ≃ (C ν).ι,
        (∀ j, (C ν).row (e j) = row j) ∧ (∀ ls j, (C ν).mass ls (e j) = ν (g ls j))

namespace Follows

variable {C : D.Trace → M.Crop}

lemma probe (h : Follows D C) (ls) (test : M.param.Touch → ℝ) :
    ∃ g, ∀ ν, D.Balanced ν →
      ∑ i, test ((C ν).row i) * (C ν).mass ls i = ν g := by
  obtain ⟨J,_,row,g,u⟩ := h
  refine ⟨∑ j, test (row j) • g ls j, fun ν hν => ?_⟩
  obtain ⟨e,a,b⟩ := u ν hν
  rw [← e.sum_comp, map_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [a,b,map_smul]; rfl)

lemma rows (h : Follows D C) :
    ∃ u : Set M.param.Touch, u.Finite ∧ ∀ ν, D.Balanced ν → Set.range (C ν).row = u := by
  obtain ⟨J,_,row,_,h⟩ := h
  refine ⟨_, Set.finite_range row, fun ν hν => ?_⟩
  obtain ⟨e,a,-⟩ := h ν hν
  rw [← show _ ∘ e = row from funext a, Set.range_comp, e.surjective.range_eq, Set.image_univ]

end Follows
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
