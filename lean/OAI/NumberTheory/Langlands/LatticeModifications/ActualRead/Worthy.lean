module

public import OAI.NumberTheory.Langlands.LatticeModifications.ActualRead.Source
public import OAI.NumberTheory.Langlands.LatticeModifications.Lanes

/-!
# Bare Frame reader
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.ActualRead

open Filter Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Author Lander
open scoped Ac
attribute [local instance] Podium.minusQ

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {B : Backdrop} [QLinear B.N] {G : Foundry B S} {H : Fleet B.rates p} {s : G.Shop}
  {M : Actual B p} (h : M.Warranty s l H)
  {I : Type} {U : UFrame I} {b : Album h.tape U} (a : b.Snap)

structure Desk : Prop where
  ready : G.Ready
  staffed : (actor h).Staffed
  key : (tailor h).Key s
  back : M.R.Back

theorem desk : Desk h where
  ready := h.ready
  staffed := h.charter.staffed _
  key := h.charter.key _
  back := h.polished.back

/-- Era Frame qualifications.
`clear` already gives `a.shooting.Booked`. -/
structure Worthy (g : Face) : Prop extends Source h a where
  desk : Desk h
  age : b.run.years.Age U b.run.buttons (fun _ => S.clock.totalDim) a.d g a.m
  clear : ∃ f, g ⊆ f ∧ a.Clear f
  covers : a.d.Covers g
  aperture_eq : (aperture h b).val = b.W
  widest_eq i : (widest h b i).val = b.e i
  year_receipt : ∀ᶠ i in U.f, (a.m i).Sound ∧ (a.m i).tray = a.d.tray i ∧ Matches h a i

theorem worthy {β : Legend.Patch l} (r : b.Enlisted β)
    (g : Face) (hg : a.Lane g) : Worthy h a g := by
  obtain ⟨f,hf,sub⟩ := hg.focus
  have age := r.age hf hg.nonempty hg.covers
  have pos : 0 < b.W := zero_lt_one.trans_le r.ge
  refine
    { toSource := source ..
      desk := desk ..
      age
      clear := ⟨_,sub,hf.clear r.toRange⟩
      covers := hg.covers
      aperture_eq := by simp only [aperture, Cloud.normalize_pos pos]
      widest_eq := fun i => by simp only [widest, Cloud.normalize_pos (pos.trans_le (r.high i))]
      year_receipt := ?_ }
  filter_upwards [age.sound, age.decks.tray] with i si t
  exact ⟨si,t,spark _ _ _ (t.trans (hf.back _).symm)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ActualRead
