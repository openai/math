module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wand.Vessel
import OAI.NumberTheory.Langlands.LatticeModifications.Wand.Bowl.Route
import OAI.NumberTheory.Langlands.LatticeModifications.Wand.Bowl.Payout
import OAI.NumberTheory.Langlands.LatticeModifications.SplitFacts

/-!
# Gain theorem

Use Route (tensor identification) and Payout (pricing estimate).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wand

open scoped Ac
open Bowl

public theorem vessel : Vessel := by
  intro F _ _ S p l y _ K R C _ _ _ _ _ _ _ _
    D x r A b hb k v s L X u hu M err hb' m offer pay
  let meter := fun z : (Σ j, Fin (L j)) =>
    D.vox.chip (x b) (pair k)
      ((X z.1 z.2).songs (s z.1) b hb' m) ((s z.1).score b)
  obtain ⟨e, he⟩ := Bowl.route (S := S) k hb D.vox x r
  exact Bowl.payout meter (fun z => offer (retain b k) z.1 z.2) (fun z => offer ⊤ z.1 z.2)
    (D.rep.solder e) (fun z => (D.solder ..).trans (he (s z.1) (X z.1 z.2))) hu pay

end OAI.NumberTheory.Langlands.LatticeModifications.Wand
