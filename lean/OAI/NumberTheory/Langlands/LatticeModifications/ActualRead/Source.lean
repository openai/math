module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

/-!
# Station primitives read from arithmetic hardware

These are the *objects in use*, independently of policies on which
stages are active, which users have been given gauges, etc.
Frame vocabulary (left) in terms of `issuer` vocabulary (right).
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

/-- The annual issuer tailor. -/
abbrev tailor := (M.issuer h.polished).tailor

/-- On the actual armor. -/
abbrev actor := (tailor h).actor s

/-- The positive book in badge coordinates. -/
abbrev book (r) := ((actor h).chart r).book

/-- The section grade: annual V of each token word, as a graded algebra. -/
abbrev grade := (actor h).gear

/-- Frame width. In range, these have the asserted dimensions.
Using positive widths here keeps all coefficient-system comparisons
definitional. -/
abbrev aperture (b : Album h.tape U) := Cloud.normalize b.W
abbrev widest (b : Album h.tape U) (i) := Cloud.normalize (b.e i)

/-- Frame primitives from this actual issuer.
See also `spark`, kept separate because it requires tray agreement. -/
structure Source : Prop where
  plate : h.plate.actor = actor h
  year i : b.run.years i = (actor h).year (aperture h b)
  buttons i : b.run.buttons i = (actor h).buttons (aperture h b)
  grade_on i : (b.run.years.machine a.m).R i = grade h (a.m i)
  book_on i : a.shooting.b i = book h (a.m i)
  bare i : b.run.years.lamp a.m i = M.A.op.armor.lamp (aperture h b)
  paid i : a.paid.lamp i = M.A.op.lamp (aperture h b) (widest h b i)
  holder i :
    a.holder i = (M.toPodium.pay h.polished.back (aperture h b) (widest h b i)).holder

theorem source : Source h a where
  plate := rfl
  year _ := rfl
  buttons _ := rfl
  grade_on _ := rfl
  book_on _ := rfl
  bare _ := rfl
  paid _ := rfl
  holder _ := rfl

/-- Compatibility with a year spark is given as equality including indices. -/
def Matches (i : I) : Prop :=
  Sigma.mk (β := fun t : Tray => Spark S _ t.badgeZoom
      (a.shooting.run.locker i).gear (a.shooting.b i)) (a.shooting.back i).tray
    (a.shooting.series i) =
  ⟨(a.m i).tray, M.spark h.polished s h.tuned (a.m i) (widest h b i)⟩

theorem spark (i) (j : (a.m i).tray = (a.shooting.back i).tray) : Matches h a i :=
  h.tape.wrap _ _ j (fun t k => Sigma.mk (β := fun t : Tray => Spark S _ t.badgeZoom
    (a.shooting.run.locker i).gear (a.shooting.b i)) t k = _) rfl

end OAI.NumberTheory.Langlands.LatticeModifications.ActualRead
