module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Primer
public import OAI.NumberTheory.Langlands.LatticeModifications.Coast

/-!
### Prescribing marker requests for Trace

At a Primer, for any ordinary lineup (possibly infinite), with a finite set V
of places containing the donors' places, any marker over the splitter integral at V can be
exhibited in white frames not just with Good and Coastal, but also
using valid requests. Concrete Chow.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open ArithmeticIntersections Arith Supply Wall Solo Moray Billet FieldSetup Seaboard
open scoped AG.Concrete Concrete

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [HaveBridge] [Rialto.AtlasAPI]
  {W : Palace S} {r : Reservoir} {R : Type}

theorem Primer.prescribe (P : Primer W r) (L : Lineup W R) (ord : L.a.Ordinary)
    (m : L.Seal) (V : Set (FinPlace S.E)) [Finite V] {T : Finset Nat.Primes}
    (hv : ∀ d, (L.donor d).l.v.val ∈ V)
    (ht : ∀ d, (L.donor d).p ∈ T) :
    ∃ f, L.Simultaneous (integralAt V).subtype f ∧
    ∀ z : (L.a.profile false).Marker m.val (integralAt V),
      ∃ s, z.Fits s ∧ s.Proper ∧
        ∃ q,
          let e := L.marker m z s (S.white T) f q
          e.Good ∧ e.Coastal ∧ ∀ d, letI := P.action (L.donor d); (e.request d).Valid := by
  obtain ⟨f, h, create⟩ := L.supply_marker m V hv ht
  refine ⟨f, h, fun z => ?_⟩
  obtain ⟨s, hs, hp, atRows, anyInk⟩ := create z
  have ink (d : R) :
      ∃ q, letI := P.action (L.donor d); (L.center m d).Spec (z.baseChange (f d)) q := by
    let := P.action (L.donor d)
    exact (P.armoire (L.donor d) (g := L.g d) (fun _ => ord)).parade.graph _ _
  choose q hq using ink
  exact ⟨s, hs, hp, q, (anyInk q).1, (anyInk q).2, fun d =>
    ⟨(atRows d).1, (atRows d).2, hq d⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
