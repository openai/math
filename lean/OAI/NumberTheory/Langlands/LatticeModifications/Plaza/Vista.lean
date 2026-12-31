module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vase
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Lifts
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Thrift
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Prices
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Proxy

/-!
# From an earlier to a later palette

Interface. Given thin incidence as in `Solo.Pulp.Thin`:

* Entry is oriented: preserves prices etc.
* At stations with service, with the Vase policy, it is an
  isomorphism (up modes).
* Thus Thrift of a pulled-back charge suffices for Thrift
  on the wider palette.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo DG _root_.CategoryTheory

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  {W : Palace S}

abbrev Station.petalVenue {I : Type} {U : UFrame I} (H : Station W U)
    (c : Seal.Mode) (A : Face) :=
  (H.star.years I).venue U c A H.recd

structure Vista (W : Palace S) (r : Wall.Reservoir) (D : Daylight S) : Prop where
  oriented {I : Type} {U : UFrame I} {H : Station W U}
      (h : H.Site D r) (c : Seal.Mode)
      {A B : Face} (s : B = H.F ∨ B = H.G) (t : H.p.Thin A B) :
      H.p.Oriented (H.petalVenue c A) (H.petalVenue c B) (H.petalEntry c A B)
  identity {I : Type} {U : UFrame I} {H : Station W U}
      (h : H.Site D r) (c : Seal.Mode) {B : Face} (s : B = H.F ∨ B = H.G) :
      H.petalEntry c B B = 𝟙 _
  visa (vase : Vase W r D)
      {I : Type} {U : UFrame I} {H : Station W U} {C}
      (h : H.Serves D r C) {c : Seal.Mode} (up : c.up)
      {A B : Face} (s : B = H.F ∨ B = H.G) (t : H.p.Thin A B) :
      H.Visa c A B
  thrift (vase : Vase W r D)
      {I : Type} {U : UFrame I} {H : Station W U} {C}
      (h : H.Serves D r C) {c : Seal.Mode} (up : c.up)
      {A B : Face} (s : B = H.F ∨ B = H.G) (t : H.p.Thin A B)
      {m} {ψ : (H.petalVenue c B).C.triCat → ℝ}
      (i : ∀ {X Y}, (X ≅ Y) → ψ X = ψ Y) :
      Pair.Thrift (H.petalVenue c A).P m ((H.petalEntry c A B).pull ψ) →
      Pair.Thrift (H.petalVenue c B).P m ψ
  proxy {I : Type} {U : UFrame I} {H : Station W U}
      (h : H.Site D r) (c : Seal.Mode)
      {A B : Face} (s : B = H.F ∨ B = H.G) (t : H.p.Thin A B) :
      H.petalEntry c A B = H.p.rankProxy c A B H.i H.i

theorem Vista.pricesBack {r : Wall.Reservoir} {D : Daylight S}
    (v : Vista W r D) (vase : Vase W r D)
    {I : Type} {U : UFrame I} {H : Station W U} {C}
    (h : H.Serves D r C) {c : Seal.Mode} (up : c.up)
    {A B : Face} (s : B = H.F ∨ B = H.G) (t : H.p.Thin A B) :
    PricesBack (H.petalVenue c A) (H.petalVenue c B) (H.petalEntry c A B) := by
  have o := v.oriented h.toSite c s t
  have := (v.visa vase h up s t).iso
  exact .of_passport o.left o.right o.passport o.admits

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
