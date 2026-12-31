module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cashier
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Easel
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage.Casting
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus.Atelier
import OAI.NumberTheory.Langlands.PayProof

/-!
# Turning salary issuance into a Deal offer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Salaire

set_option autoImplicit false

variable [Serre.Available.{0}] [Db.Law] {F : Face}
  {O : Objective (f.years I) U F m} {g : Focus O} {e : Spool f U}
  {Z : Type} [GeneralizedBooleanAlgebra Z]

namespace Cashier

variable {x : Cashier g}
  (c : Contract x.actor Z)
  (d : Gear (f.years I) U m F)
  (k : Camera e g) (l : Lens g)
  {S : f.A U}
  (pin : Mor (k.world S) (O.gen.obj (d.load x.actor O.root)))

include x in
/-- What the camera sees of the rooted pin. -/
def visit (p) (hp : O.fol.roll.live O.root p)
    (h : x.actor.live (d.load x.actor O.root) p) :
    Mor (f.see U ((l.photo p hp).wire ⊗ₒ S)) (d.meal x.actor O.root p) :=
  (k.read l p hp S).hom ≫ₐ (g.Γ p).map pin ≫ₐ
    (g.ready.snap _ p h).hom ≫ₐ d.link x.actor O.root p

variable {a : O.Scope}
  (K : ∀ i : a.Eye, Z → Sb ((l.shot i).wire ⊗ₒ S))
  (mass : a.Eye → Z → ℝ)

abbrev packet (p) := d.width x.actor O.root p
abbrev pay (p) := c.due O.root p

/-- Certification of a salary for a static wire. -/
structure Poster : Prop where
  valid : c.Valid d
  covers (p) : c.ok O.root p →
    O.fol.roll.live O.root p ∧ x.actor.live (d.load x.actor O.root) p
  mono (p) : c.ok O.root p → ∀ hp h, (visit d k l pin p hp h).Monic
  range (p) : c.ok O.root p → ∀ hp h,
    (visit d k l pin p hp h).range = c.wage.cut (packet (x := x) d p) (pay c p) _
  ok (i : a.Eye) : c.ok O.root i.p
  soaked (i : a.Eye) (z) (h) :
    (f.see U).sub (K i z) =
      (visit d k l pin i.p i.live h).pull (c.wage.recipe.k (packet (x := x) d i.p) _ z)
  quoted (i : a.Eye) :
    ∃ r, c.wage.Amount r (packet (x := x) d i.p) (pay c i.p) (d.joint x.actor O.root i.p) 1 ∧
      mass i = r.earn (packet (x := x) d i.p) (pay c i.p)

abbrev Collected (Ω : Z) {T} (d : Z → Mor (k.world S) T) :=
  ∀ i : a.Eye,
    (Above (g.Γ i.p) 0 T ∧ Below (g.Γ i.p) 0 T) ∧
    Assembly Ω (fun z => (f.see U).sub (K i z)) (mass i)
      (fun z => (k.read l i.p i.live S).hom ≫ₐ (g.Γ i.p).map (d z))

variable {c d k l pin K mass}

theorem collect [CanvasLaw] [Salaire.Law] [U.CI]
    (h : Poster c d k l pin K mass)
    (sharp : g.Sharp) {n} (valid : O.fol.studio.Valid O.L n)
    (inst : x.actor.Installed) :
    ∃ T, ∃ d : Z → Mor (k.world S) T, Collected k l K mass c.mask d := by
  obtain ⟨b⟩ := g.lamp sharp valid
  have good : g.Y.Good 1 := g.ready.tails.toGood
  have fits p (op : c.ok O.root p) hp hq :
      ∃ i : IsoA (c.row d O.root p).src (f.see U ((l.photo p hp).wire ⊗ₒ S)),
        i.hom ≫ₐ visit d k l pin p hp hq = c.insert d O.root p :=
    Wage.fits (h.mono p op hp hq) (h.range p op hp hq)
  have stamp p hp hq (i : IsoA (c.row d O.root p).src (f.see U ((l.photo p hp).wire ⊗ₒ S)))
      (eq : i.hom ≫ₐ visit d k l pin p hp hq = c.insert d O.root p) :
      (IsoA.trans i (k.read l p hp S)).hom ≫ₐ (g.Γ p).map pin ≫ₐ
        (g.ready.snap _ p hq).hom ≫ₐ d.link x.actor O.root p = c.insert d O.root p :=
    (Mor.seq_assoc ..).trans eq
  have anchor : c.Anchored d O.root (b.aim pin) := by
    refine Or.inl ⟨g.Y, b.lit g.sight, 1, good, ?_⟩
    intro p op hq
    have hp := (h.covers p op).1
    obtain ⟨i,hi⟩ := fits p op hp hq
    exact Focus.track k pin hq _ b hp _ _ (stamp p hp hq i hi)
  obtain ⟨_,cash,issued⟩ := Salaire.Law.issue inst h.valid anchor
  obtain ⟨T,d',j,hj⟩ := b.fetch cash
  refine ⟨T,d', fun u => ?_⟩
  have op := h.ok u
  have hq := (h.covers _ op).2
  obtain ⟨i,hi⟩ := fits _ op u.live hq
  have m : Mor.Monic (c.insert d O.root u.p) := c.wage.cropped_mono ..
  obtain ⟨pos,t,sq⟩ := Focus.read k pin hq _ b cash d' j hj (c.row d O.root u.p) _
    (issued good (b.lit g.sight) u.p op hq) m _ (stamp _ _ hq i hi)
  obtain ⟨r,hr,eq⟩ := h.quoted u
  refine ⟨pos, Wage.recast hr (fun z => h.soaked u z hq) eq i hi t (fun z => ?_)⟩
  rw [Mor.seq_assoc]
  exact (Mor.seq_assoc ..).symm.trans (sq z)

end Cashier
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
