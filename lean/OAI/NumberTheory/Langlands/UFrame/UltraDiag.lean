module

public import OAI.NumberTheory.Langlands.StorageTransport
public import OAI.NumberTheory.Langlands.UFrame.StorageUltra

/-!
# Diagonal store map
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame
variable {I : Type*} (U : UFrame I) (S : Store)

def diagStore : S.Hom (U.store fun _ => S) where
  region r := U.cls fun _ => r
  move m := U.cls fun _ => m
  bot := rfl
  inf _ _ := rfl
  sup _ _ := rfl
  tiny h := Filter.Eventually.of_forall (fun _ => h)
  one := rfl
  mul _ _ := rfl
  act _ _ := rfl
  agree h := (U.store_agree _ _ _ _).mpr (Filter.Eventually.of_forall fun _ => h)

end OAI.NumberTheory.Langlands.UFrame
