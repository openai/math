module

public import OAI.NumberTheory.Langlands.Tower.Move
import OAI.NumberTheory.Langlands.Tilt.CpDense

/-!
# Parameters in the tilt
-/

namespace OAI.NumberTheory.Langlands.Param

public theorem generates_of_dense {F : Type} [NormedField F] (x : F)
    (h : Dense {y : F | IsAlgebraic (Subfield.closure ({x} : Set F)) y}) : Generates x := by
  intro K hx hc ha y
  let L := Subfield.closure ({x} : Set F)
  have hi : L ≤ K := Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr hx)
  let : Algebra L K := (Subfield.inclusion hi).toAlgebra
  let : IsScalarTower L K F := .of_algebraMap_eq fun _ => rfl
  apply closure_minimal _ hc (h y)
  intro z hz
  have : IsAlgebraic L z := hz
  exact ha z this.isIntegral.tower_top

variable (p : ℕ) [Fact p.Prime]

public theorem generates_eps : Generates (Tilt.eps p).val :=
  generates_of_dense _ (Tilt.dense_algebraic_eps p)

public theorem generates_eps_sub_one : Generates ((Tilt.eps p).val - 1) := by
  intro K hx
  exact generates_eps p K (by simpa using K.add_mem hx K.one_mem)

public theorem generates_pFlat : Generates (Tilt.pFlat p).val :=
  generates_of_dense _ (Tilt.dense_algebraic_pFlat p)

public theorem generates_uniformizer (x : Tilt p (Cp p)) (L : IntermediateField ℚ_[p] (Cp p))
    [FiniteDimensional ℚ_[p] L] (hx : x.sharp ∈ L) (hlt : ‖x.sharp‖ < 1)
    (hmax : ∀ z ∈ L, ‖z‖ < 1 → ‖z‖ ≤ ‖x.sharp‖) :
    Generates x :=
  generates_of_dense _ (Tilt.dense_algebraic_of_uniformizer p x L hx hlt hmax)

end OAI.NumberTheory.Langlands.Param
