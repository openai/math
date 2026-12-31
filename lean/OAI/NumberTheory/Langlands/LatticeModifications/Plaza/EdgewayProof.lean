module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Edgeway
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Pot
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.ReadStep
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Frosting

/-!
# Crossings for elementary steps
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open ArithmeticIntersections Arith Supply Solo Single DG _root_.CategoryTheory

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  {W : Palace S} {I : Type} {U : UFrame I}

variable {r : Wall.Reservoir} {D : Daylight S}
  {H : Station W U} {C : Worth.Patch S} {c : Seal.Mode}

open Edge

private lemma systems (vase : Vase W r D) (h : H.Serves D r C) (up : c.up) (e : H.spool) :
    Nonempty (H.Y c e) ∧ Nonempty (H.X c e) := by
  have self : Rose H.θ H.G H.F := ⟨le_rfl, le_rfl, H.θ.left.2, H.θ.right.2⟩
  have a := vase.incidence h
  exact ⟨a.y up self e, a.x up self e⟩

private lemma fare_entry (v : Vista W r D) (h : H.Serves D r C) (p : H.Pricing D r c)
    {A B} (s : B = H.F ∨ B = H.G) (t : H.p.Thin A B) :
    Fare (rail H) c A B H.i H.i (H.petalEntry c A B) where
  thin := t
  winter := p.entry s t
  shows := (v.oriented h.toSite c s t).shows_panels t.sub

private lemma fare_walk (v : Vista W r D) (h : H.Serves D r C) (p : H.Pricing D r c)
    {i} (b : H.Border i) {B} (s : B = H.F ∨ B = H.G)
    (fit : (H.p.patch I).Fits ⊤ B H.P.face i) :
    Fare (rail H) c B B i H.i (H.approach i c B) where
  thin := .self _ _
  winter := p.walk s fit b.tempo
  shows hz hw re im := by
    -- First change pads, then lift within the same palette.
    have a := fare_entry v h p s (.self _ _)
    rw [v.identity h.toSite c s] at a
    have path := (p.walk_shows s fit b.tempo hz).trans (a.shows hz hw re im)
    erw [one_mul, Category.comp_id] at path
    exact path

lemma Edgeway.make
    (vase : Vase W r D) (pot : Pot W r D) (q : Quilt W r D)
    (v : Vista W r D) (f : Frosting W r D) (read : ReadStep W r D) :
    Edgeway W r D where
  bud {_ _ H _} h {G _} R left right {c} up :=
    let p := f.issues vase h up
    { m_eq := rfl
      kappa_eq := rfl
      fareY := fare_entry v h p (.inr rfl) left
      fareX := fare_entry v h p (.inl rfl) right
      systems := systems vase h up
      footprint y' x' y x := pot.footprint h up R
        (v.visa vase h up (.inr rfl) left) (v.visa vase h up (.inl rfl) right) y x y' x'
      decode keep {_} y' {_} y {_} hψ pulse Ω L := by
        change G = H.G at keep
        subst G
        rw [v.identity h.toSite c (.inr rfl), hψ.pull_id]
        exact H.decode_bud R (y' := y') (y := y) }
  repad {_ _ _ _} h {_ q₀} b k {_} up :=
    let p := f.issues vase h up
    { m_eq := rfl
      kappa_eq := rfl
      fareY := fare_walk v h p b (.inr rfl) k.toSite.fitsY
      fareX := fare_walk v h p b (.inl rfl) k.toSite.fitsX
      systems := systems vase h up
      footprint := (q.joined h b k up).footprint
      decode _ {_} y' {_} y {_} hψ pulse Ω L :=
        read.decode_repad (q := q₀) (y' := y') (y := y) (p := pulse) (Ω := Ω) (L := L)
          h.toSite k.toSite b.tempo.le up hψ }
  identity h := v.identity h.toSite

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
