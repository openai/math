module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Original
import OAI.NumberTheory.Langlands.LatticeModifications.OrdinaryScript
import OAI.NumberTheory.Langlands.LatticeModifications.Book.TensorBookValid
import OAI.NumberTheory.Langlands.FBTensorStrict
import OAI.NumberTheory.Langlands.TensorSbBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands

open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place

open scoped Ac WindowOp

set_option autoImplicit false

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {g : Foundry B S} {s : g.Shop} {l : S.Scope p} {H : Fleet B.rates p}
variable {m : Actual B p} {h : m.Warranty s l H} {r : (m.script S).Record}
variable (o : Original h r) {A D J : Badges} (e : CatWords A D J)

include o e

theorem integral (j : J ⊆ r.tray.badges) :
    ((reserves h r).mul A D J).IsIso ∧ ((revenue h r).mul A D J).SplitEpi := by
  have a : ((reserves h r).mul A D J).IsIso := by
    rw [o.ambient]
    have neutral : ((basis g r.tray).mul A D J).IsIso :=
      ((o.library _).op.tensor (o.ribbon _)).mul_iso (o.zoom e) (Finset.Subset.refl _)
    let f := Low.flip m.toPodium.cast
    exact (f.mul _ _).hom_isIso.seq (f.map_isIso neutral)
  obtain ⟨rc, hc⟩ := o.epi J j
  refine ⟨a, rc ≫ₐ a.iso.inv ≫ₐ claim h r A ⊗ₐ claim h r D, ?_⟩
  rw [Mor.seq_assoc, Mor.seq_assoc, ← o.juxtaposition.mul e j]
  change rc ≫ₐ a.iso.inv ≫ₐ a.iso.hom ≫ₐ _ = _
  rwa [← Mor.seq_assoc _ _ (claim ..), a.iso.inv_hom, Mor.aid_seq]

/-- Even pre-ribbon evaluation subbundle inclusions are literal integral. -/
theorem preIntegral (j : J ⊆ r.tray.badges) :
    let L (E : Badges) : CutLift (seed r E) := Classical.ofNonempty
    let k := (L A).incl ⊗ₐ (L D).incl
    (∀ E, (L E).incl.StrictMono ∧ ∀ w, ((win w).map (L E).incl).range = genRed w (seed r E)) ∧
    k.StrictMono ∧
    ∃ i : Mor (L J).obj ((L A).obj ⊗ₒ (L D).obj), i.StrictMono ∧
      i ≫ₐ k ≫ₐ stack r A D J = (L J).incl := by
  intro L k
  have t : k.StrictMono :=
    show ((L A).incl ⊗ₐ (L D).incl).StrictMono from
      wr_seq_wl (L A).incl (L D).incl ▸ ((L A).mono.tensor_right _).seq ((L D).mono.tensor_left _)
  refine ⟨fun E => ⟨(L E).mono, fun _ => rfl⟩, t, ?_⟩
  obtain ⟨i,hi⟩ := (t.seq (o.pre e j).1.strictMono).exists_lift (L J).incl (fun w => by
    rw [AF.map_seq, Mor.range_seq]
    change _ ≤ ((win w).map (stack r A D J)).push
      (((win w).map (L A).incl) ⊗ₐ ((win w).map (L D).incl)).range
    rw [Mor.range_tensor]
    exact (o.pre e j).2.1 w)
  exact ⟨i,Mor.StrictMono.of_seq ((congrArg _ hi).mpr (L J).mono),hi⟩

omit o e
variable (h r)

/-- Also in Spark, before windows. -/
theorem integralSpark (w) :
    let x := h.tape.spark r w
    let f := m.toPodium.speaker h.polished.back
    x.amb.map f = reserves h r ∧ ∀ A, f.map (x.send A) = claim h r A :=
  ⟨rfl,fun _ => rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
