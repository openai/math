module

public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import OAI.NumberTheory.Transcendence.Shared.ModCyc

/-! # Adelic cyclotomic character -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

def cycHatVal (g : GQ) : ZHat :=
  ZHat.lift (fun n => modCyc n g) fun _ _ h => cast_modCyc h g

lemma mod_cycHatVal (n : ℕ) [NeZero n] (g : GQ) :
    ZHat.mod n (cycHatVal g) = modCyc n g :=
  ZHat.mod_lift _ _ ⟨n, NeZero.pos n⟩

/-- Adelic cyclotomic character on the absolute Galois group of ℚ. -/
def cycHat : GQ →* ZHatˣ :=
  MonoidHom.toHomUnits
    { toFun := cycHatVal
      map_one' := ZHat.eq_of_mod fun n _ => by simp [mod_cycHatVal]
      map_mul' := fun _ _ => ZHat.eq_of_mod fun n _ => by simp [mod_cycHatVal] }

lemma mod_cycHat (n : ℕ) [NeZero n] (g : GQ) :
    ZHat.mod n (cycHat g) = modCyc n g :=
  mod_cycHatVal n g

@[fun_prop]
lemma continuous_cycHat : Continuous cycHat := by
  have hc : Continuous (Units.val ∘ cycHat) := by
    refine ZHat.continuous_iff.mpr fun n => ?_
    simp_rw [Function.comp_def, mod_cycHat]
    exact ((isLocallyConstant_modCyc n).comp Units.val).continuous
  refine Units.continuous_iff.mpr ⟨hc, ?_⟩
  simp_rw [← map_inv]
  exact hc.comp continuous_inv

end OAI.NumberTheory.Transcendence
