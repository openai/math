module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Descent
public import OAI.NumberTheory.Langlands.LatticeModifications.Rasp.Glint
import OAI.NumberTheory.Langlands.LatticeModifications.Rasp.File

/-!
# Extending a tier, then applying `Rasp.Law`
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anther

open Filigree Wall Supply KH Filter PIT Moray
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p} {D : Daylight S}

lemma trim (law : Rasp.Law o l D) : Trim o l D := by
  intro W _ turn I U d y t f a j M φ v k x x' b A m bouquet tier le live live' pos ε pe near
  obtain ⟨u, be⟩ := bouquet.berth
  have valid := be.under.valid
  obtain ⟨Z, tier', sub⟩ :=
    Rasp.extend valid be.covers be.under.nonempty tier live'.white.supports le
  have collect {A x} (h : Tier d f 3 x A m) (hz : XP.Live f a x b) :
      Rasp.Collected d (fun _ => t) A φ b (pick v d A b) := by
    obtain ⟨sum, wax⟩ := bouquet.pays h hz pos
    refine ⟨_, wax, sum.sub, ?_⟩
    intro e ep
    obtain ⟨R,fills⟩ := sum.fills e ep
    exact ⟨R, fills.mono fun i h => ((div_lt_iff₀ (t.unit_pos ..)).mp h).le⟩
  exact law valid (bouquet.fits.const _) bouquet.slots bouquet.early pos
    tier tier' live live' sub (collect tier live) (collect tier' live')
    (H := fun _ => W) (ρ := fun _ => turn)
    (show 3 * ε < 10 * ε by linarith) (near tier')

end OAI.NumberTheory.Langlands.LatticeModifications.Anther
