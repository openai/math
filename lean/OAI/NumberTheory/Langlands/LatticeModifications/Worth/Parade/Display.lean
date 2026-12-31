module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Parade
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Spire.Stays

/-!
# Display on a palette / spire

Booklets which price the actual epoch poses by a site map. In
particular `Display` here is for the pair of root and satellite
poses, exactly (not just a legend reading).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth.Parade

open Filter Supply Custodian PIT
variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {q : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope q} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {M : Machine I} {p : Lamps M} {h : Holders p} {b : Books h.gears}
variable {H : Fleet R q} {t : Terrain l y} {s : Spire l} {J : Type*}
  (P : Parade H t b)

structure Prints (f : Face) (Z : Finset ℕ)
    (site : {A : Finset ℕ} → A = Z → t.venue.Pose A → J)
    (z : Booklet h b J) : Prop where
  sub : f ⊆ P.f
  slots : f.slots = Z
  ne : Z.Nonempty
  acct (α : Badges) (e : α.slots = Z) (j) :
    z.page α j = (P.light j).acct t (H.ore S) α (site e)

/-- Display on a spire. -/
structure Display (r : PIT.Station I) (D : Deck r.U) (z : Booklet h b s.Pair) : Prop where
  stays : s.Stays t.venue
  prints : P.Prints r.F s.slots (fun e => stays.both e) z
  ready : P.Ready D

end OAI.NumberTheory.Langlands.LatticeModifications.Worth.Parade
