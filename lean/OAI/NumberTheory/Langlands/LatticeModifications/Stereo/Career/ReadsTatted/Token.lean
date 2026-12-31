module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Tatted

/-!
# Trade permission

Arithmetic certificate needed for the high-width Gallery buyer.
At each sticker price for which Studio invoice is marketed, we can
read a raw horizontal receipt which is tatted, before
slot battery, specialization and epoch passages.

_Possibly varying_ tatted structure by year: no uniform bound on
expression length required.

Consumer takes as a parameter, analogous to `Stereo.Career.Collects`.
Providers: `P4` single-station arithmetic and general pair-solvers.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career

open Anchor Almanac Supply Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I : Type} {W : I → WireSys B.N} {U : UFrame I}

variable [GenericKit.{0}] [VelocityKit.{0}]

variable (K : Career s U W) (M : Meeting S W)

def ReadsTatted (wide : PIT.Qty → Prop) : Prop :=
  ∀ t, K.Covers wide t → ∀ Ω, ∃ p, K.Reads M t Ω p ∧
    ∀ᶠ i in U.f, Slot.Tatted ((K.note M.b.x M.b.z t i).unload S (W i) (p i))

variable {K M} {hi lo : PIT.Qty → Prop}

lemma ReadsTatted.mono (h : K.ReadsTatted M hi) (e : ∀ x, lo x → hi x) :
    K.ReadsTatted M lo :=
  fun t c => h t ⟨e _ c.1,c.2⟩

lemma ReadsTatted.collects (h : K.ReadsTatted M hi) : K.Collects M hi := by
  intro t c Ω
  obtain ⟨p,hp,-⟩ := h t c Ω
  exact ⟨p,hp⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career
