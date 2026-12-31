module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port.Gas

/-!
# Sell a fresh pulse at actuals

For working between two palettes, issue an actual pulse that works
for both. Compare to the sold pulse within the smaller palette.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port

open ArithmeticIntersections Arith Supply Emission Rush XP Moray Filigree Wall
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Serre.Available.{0}]
  {W : Palace S}
  {D : Daylight S} {r : Reservoir} {c : Census}
  (p : Port W D r c)
  {P : Pulp W} {g : Rise P.l Unit} {M : Pantry g}
  {G₀ G : Face} {j : ℕ} {f : S.FanMap} {K₀ : Set S.clock.Color}

include p

lemma fresh (old : M.Gate r K₀ P.t G₀ j) {K} (cove : Cove g K P.t G j)
    (f : S.FanMap) :
    ∃ o : P.toDonor.Opals,
      M.Clear (o := P.out) D r K₀ P.t G₀ j f o ∧ M.Clear (o := P.out) D r K P.t G j f o := by
  have w := (p P.toDonor).ignition.fuel
  obtain ⟨b, _, serve⟩ := w.oriel.sells _ (w.sound old.valid f)
  have new : M.Gate r K P.t G j := ⟨cove, old.valid⟩
  exact ⟨b P.t, ⟨old, fun age => serve (old.campaign w age f)⟩,
    new, fun age => serve (new.campaign w age f)⟩


lemma matchTorch [W.Installed] (v : P.Viable) {o o'}
    (ok : M.Clear (o := P.out) D r K₀ P.t G₀ j f o)
    (ok' : M.Clear (o := P.out) D r K₀ P.t G₀ j f o')
    {I : Type} {U : UFrame I} {e : Deck U} {m w} (act : P.ActDeck G₀ e m w)
    {x z} (live : Live G₀ (M.rate D K₀) x z) :
    Quoin (P.lights P.pol o w) (P.lights P.pol o' w) U G₀ m x z z :=
  ok'.quoin ok (p _).ignition (act.watch (p _).warrant v.toFits) (fun _ _ => le_rfl) live live

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port
