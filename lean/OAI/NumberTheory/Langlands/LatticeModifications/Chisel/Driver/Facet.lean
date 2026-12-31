module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Driver
import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Open

/-!
# Advice consumption theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chisel
open FieldSetup FieldSetup.Scope.Quake Filter _root_.Topology
set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {y : ℕ → S.QuakeShape}
  {I : Type u} {U : UFrame I} {v : I → Venue l y} {k : ℕ} {X : Plinth v k}

theorem Driver.facetable [U.CI] (kit : Slope.Kit) {β c} (hd : Driver U X β c) :
    Facetable U X β c := by
  refine ⟨fun adv => hd.gate kit adv, fun adv => hd.holes kit adv, ?_⟩
  intro z η hz
  obtain ⟨g,G,P⟩ := hd.polish kit hz
  exact ⟨G, P.rooted, fun _ adv _ hw =>
    ⟨hd.reaches kit adv P.rooted hz.center hw, fun _ _ ha hq => P.opens hw ha hq adv⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
