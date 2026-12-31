module

public import OAI.NumberTheory.Langlands.AbelBipro
public import OAI.NumberTheory.Langlands.AbelConcrete
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Exact context sums
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {ι : Type} [Finite ι] {C D : Ac} (F : ι → AF C D)

@[instance_reducible] def stack : AF C D where
  obj X := bipro fun i => F i X
  map f := bipro.map fun i => (F i).map f
  map_aid := by simp
  map_seq := by intros; simp only [AF.map_seq, bipro.map_seq_map]
  map_add := by intros; simp only [AF.map_add, bipro.map_add]

theorem stack_exact [Abel C] [Abel D] (h : ∀ i, (F i).Exact) : (stack F).Exact := by
  intro _ _ _ _ _ s
  exact {
    monic := (bipro.monic_map_iff _).mpr (fun i => (h i s).monic)
    epic := (bipro.epic_map_iff _).mpr (fun i => (h i s).epic)
    exact := (bipro.exact_map_iff ..).mpr (fun i => (h i s).exact)
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Console
