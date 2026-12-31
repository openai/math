module

public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Socket
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
public import OAI.NumberTheory.Langlands.Landing
import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.Low.System

/-! # Installing a landing, assuming the knob-firm lemma -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace Warehouse

open CategoryTheory.Langlands

variable (W : Warehouse S) (p : Nat.Primes) (e : (W.B.prime p).Eval)
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

omit [Wires.ExtensionKit] in
private theorem soloistExists (V : TFun W.B.R.N (FB C)) :
    letI := W.center p
    ∀ s : SkySample (W.B.prime p) C, s.Actual → s.e = e → s.projection = V →
      ∃ v, W.Landed p e V v ∧ W.f.soloist s = W.vocalist p e (V := V) v := by
  let := W.center p
  intro s hs site cast
  subst e V
  exact ⟨_, Vestibule.Registered.mk s hs, rfl⟩

variable [StarTensor C] [WindowTensor C]
variable [W.Equipped]
variable (L : Low.Landing C W.M0 (TFun.id W.B.R.N))

theorem socket
    (firm : ∀ label : L.dock.Label L.enter W.M0,
      ∀ (D : Low.Door L.B L.F) (h : L.dock.Fits D), (label.knob h).Firm)
    (supply : Spigot.Supply (fun X : W.B.R.N.op => len W.B.R.N X.unop)) :
    letI := W.center p
    ∀ s : SkySample (W.B.prime p) C, s.Actual → s.e = e →
      Landed W.B p s L →
      (s.projection.seq (genT _)).wireSys.Attained →
      Nonempty (W.Socket p e) := by
  let := W.center p
  intro s hs site land att
  obtain ⟨road, serves⟩ := land.routes W.routes
  have := land.complete
  have := land.pulls
  obtain ⟨v, hv, solo⟩ := W.soloistExists p e _ s hs site land.cast.symm
  let Match G : Prop := ∃ l : L.dock.Label G W.M0,
    l.ρ = L.label.ρ ∧ ∀ P : ∀ F, L.dock.Label F W.M0 → Prop, P _ L.label → P _ l
  have match_enter : Match L.enter := by
    rw [← TFun.id_seq L.enter]
    exact ⟨L.label, rfl, fun _ h => h⟩
  obtain ⟨label, agree, matchLabel⟩ := match_enter
  let sys : Low.System L.B .standard := {
    C := C
    F := L.F
    light := L.dock.toFlame
  }
  let a : Place.Podium W.bg := {
    A := L.B
    R := sys.stage
    emb := L.enter
    seed := road.place seedLane
    test := road.place testLane
  }
  have fits : L.dock.Fits sys.stage.door := by
    intro d hd X u b h
    exact h
  rw [← land.cast] at att
  refine ⟨⟨a, v, road, label.knob fits, sys.bright, hv, ?_, ?_, land.rote, ?_⟩⟩
  · refine ⟨?_, ?_, sys.back, firm label _ fits, ?_, rfl, rfl⟩
    · exact ⟨road.seedBank, road.testBank, road.seed_test, road.spareBank, land.supply supply⟩
    · rw [W.rank_eq]
      intro X
      exact land.rank X.unop
    · change label.ρ.Serves W.routes road
      exact agree.symm ▸ serves
  · exact ⟨⟨L.dock, fits⟩, att, inferInstance⟩
  · exact ⟨s, L.dock, fits, label, L.label, hs, site, solo, rfl, land, matchLabel⟩

end Warehouse
end OAI.NumberTheory.Langlands.LatticeModifications
