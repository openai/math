module

public import Mathlib.Topology.Separation.CountableSeparatingOn
public import Mathlib.SetTheory.Cardinal.Continuum

/-! # Size bound for pose spaces -/

public section

namespace OAI.Topology.Langlands
open Cardinal TopologicalSpace

theorem small_space (X : Type) [TopologicalSpace X] [T0Space X] [SecondCountableTopology X] :
    #X ≤ 𝔠 := by
  obtain ⟨U,_,h⟩ := exists_seq_separating X (p := IsOpen) isOpen_univ Set.univ
  let f (x : X) : Set ℕ := {n | x ∈ U n}
  have hf : Function.Injective f := fun x y e =>
    h x trivial y trivial fun n => Set.ext_iff.mp e n
  apply (mk_le_of_injective hf).trans
  simp

end OAI.Topology.Langlands
