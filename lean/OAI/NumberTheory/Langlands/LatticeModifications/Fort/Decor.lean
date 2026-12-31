module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Reload
public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Magazine.Rampart
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.GrantFee

/-!
# Palm grants from clearance: interface

Activated property of a warranty. Special case of what the
proof gives suffice for decorated applications; in particular
we specialize to one static clearance at an in-focus unary shot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort

open _root_.Filter Wall Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Author Filigree Moray

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}

namespace Magazine

/-- Admission to grants via priced rigs. -/
abbrev fares (M : Magazine g) (G : Face) (z : g.Tags)
    {y} (t : Terrain l y) :=
  Palm.fares M.D.A ((g.solo z).dial (g.solo_sound z) G (t.sched.paint G))
    M.money M.cachet M.lot

end Magazine

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] {B : Backdrop} {m : Actual B p}
variable [QLinear B.N] {o : Foundry B S} {s : o.Shop}
  {H : Fleet B.rates p}

/-- At unary aperture strictly within the rate, clearance
at the photo gives a Palm grant. -/
structure Decorated (D : Daylight S) (r : Reservoir) (c : Census)
    (h : m.Warranty s l H) : Prop where
  grant {I : Type} {U : UFrame I} {b : Album h.tape U}
      (eq : b.H = H) (range : b.Range) (ci : U.CI)
      {x : b.Snap} {G f : Face} (focus : x.InFocus f) (cover : x.d.Covers G)
      {g : Rise l Unit} {P : Pantry g} {K j v} {op : KH.Ribbon m.outpost S}
      (clear : P.Clear D r K x.t G j v op)
      (fuel : Moray.Fuel D r c m.outpost l)
      {d : Diadem g} {k : Crown d} {z : P.L.Seal}
      (cut : Cutglass d) (ok : c.accept k) (az : P.L.Aligned v z)
      {a} (ha : a ∈ Set.Ioo 0 (P.rate D K))
      (mode mode' : Seal.Mode) :
    Palm.Grant mode (((cache P k v z).photo x (beta g) G j).bounty mode)
      ((narrow b (fun _ => op)).gadget U G a x.m mode')
      (tariff S.clock.totalDim) ((cache P k v z).fares G (beta g) x.t)

end OAI.NumberTheory.Langlands.LatticeModifications.Fort
