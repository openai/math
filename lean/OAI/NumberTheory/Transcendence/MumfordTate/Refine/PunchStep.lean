module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Punch
import OAI.NumberTheory.Transcendence.MixedTate.Cell.TensorCone
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Vanish

/-! # Cohomological bound for cubical replacement -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Transcendence.Cube
open Cell Cx

universe vJ vC uJ uC u

theorem PunchIso.assemblyStep : PunchIso.{vJ,vC,uJ,uC,u} where
  bijective {ι} _ _ {J} _ {C} _ F A P n h := by
    let g := tensorMap F (𝟙 A) (augBase ι)
    have hc (m : ℤ) (hm : m = n ∨ m = n+1) :
        Subsingleton (((Cell.cone g).coh P).H m) := by
      let e : tensor F A (baseCell ι) ≅ Cell.cone g :=
        tensorIso F (Iso.refl _) (augBaseIso ι).symm ≪≫ tensorConeRight F A (augBase ι)
      rw [vanish_iff (pullIso P e), ← vanish_iff (flatten F P A (baseCell ι))]
      exact A.vanish (fun i ↦
        (vanish_cell_iff P (vertex F (A.X i)) _).mp (h i _ (by omega)))
    have bij : Function.Bijective ((pull P g).H n) :=
      ⟨inj_of_exact_zero ((coneLES P g).mid n) (hc _ (.inl rfl)),
        surj_of_exact_zero ((coneLES P g).right rfl) (hc _ (.inr rfl))⟩
    erw [punchAug,pull_comp,comp_H]
    exact bij.comp (iso_qiso (pullIso P (tensorSingleRight F A _)) n)

end OAI.NumberTheory.Transcendence.Cube
