module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail.Link
public import OAI.NumberTheory.Langlands.LatticeModifications.EavesCar
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Shared
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Unified

/-! # Coherent tester comparison over the overlap -/

@[expose] public section

noncomputable section


-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
open _root_.CategoryTheory DG Emission Supply Licence FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T) (s : ℕ → ℕ)

/-- At a Years port, over the same venue of sections.
Compare evaluation by two testers along a span from a third tester.
Variant domestic-to-official, and variant official-to-official.

Conclusion certified enhanced isomorphism of the evaluations on restriction;
at the individual packet evaluations certified as well;
and the isomorphism pins the positive identifications on bonus seeds. -/
structure Muffs : Prop where
  fuel {π} : (stock P π).Arsenal s →
    Fuel (P.F.degrees s) (studio P π).test
  native
      {π} (a : (stock P π).Arsenal s)
      {S : Test P.F} (h : Fuel (P.F.degrees s) S)
      (l : Rail S (small P).test) (r : Rail S (studio P π).test)
      (k : ((small P).roll.via l.f).Match ((studio P π).roll.via r.f))
      {m} {e : P.Extension} (cert : e.Certified) {z : P.Sibling m e}
      {Y : Mint P.heart} (y : Y.Good 1)
      (x : P.bill.studio.Sightline P.F.cone m Y)
      (w : P.Monitor s Y π z) :
      ∃ b : Rail.Link l r (P.bill.studio.look Y P.F.cone m) w.view,
        b.Firm ∧ ∀ j t h,
          (b.slice t).hom.app (P.earned m j) ≫ (w.iso j _ h).hom =
            (x.iso (P.key j) _ (k.live h)).hom ≫ Y.up.map (k.iso j t h).hom
  official
      {π ρ} (a : (stock P π).Arsenal s) (d : (stock P ρ).Arsenal s)
      {S : Test P.F} (h : Fuel (P.F.degrees s) S)
      (l : Rail S (studio P π).test) (r : Rail S (studio P ρ).test)
      (k : ((studio P π).roll.via l.f).Match ((studio P ρ).roll.via r.f))
      {m} {e : P.Extension} (cert : e.Certified) {z : P.Sibling m e}
      {Y : Mint P.heart} (y : Y.Good 1)
      (x : P.Monitor s Y π z)
      (w : P.Monitor s Y ρ z) :
      ∃ b : Rail.Link l r x.view w.view,
        b.Firm ∧ ∀ j t h,
          (b.slice t).hom.app (P.earned m j) ≫ (w.iso j _ h).hom =
            (x.iso j _ (k.live h)).hom ≫ Y.up.map (k.iso j t h).hom

variable {P s}

theorem makeMuffs [CanvasLaw] [Pair.Illum.Gear.Gels]
    (v : P.bill.studio.Valid P.F.cone (P.F.light s))
    (g : P.H.Coherent)
    (pair : ∀ π, (stock P π).Arsenal s → Pair P s π) :
    P.Muffs s := by
  have fam m : P.Family m :=
    ⟨v.ready,v.tiny m,⟨fun _ => Complex.I,fun _ => by simp⟩⟩
  have sparse := join_witness g v
  constructor
  · exact fun a => (unity_fuel (pair _ a)).2
  · intro π a S h l r k m e cert z Y y x w
    let e' := cert.toAccounted
    have b := pair π a
    obtain ⟨fx,fy⟩ := unity_fuel b
    exact (Rail.link l r
      ((v.watch (P.F.degrees s) y x).pre P.join)
      (Monitor.less w e' (fam m)) ((lessMatch e' k).post Y.up)
      ⟨fun j => b.valid.tail j,fun _ => (Y.lift _).2⟩
      v.ready y.metal (sparse _) h fx fy :)
  · intro π ρ a d S h l r k m e cert z Y y x w
    let e' := cert.toAccounted
    have b := pair ρ d
    let k' : (((studio P π).roll.via l.f).pre (swell e')).Match
        (((studio P ρ).roll.via r.f).pre (swell e')) :=
      ⟨k.live,k.iso,@k.test,fun a => k.edge _⟩
    exact (Rail.link l r
      (Monitor.less x e' (fam m)) (Monitor.less w e' (fam m)) (k'.post Y.up)
      ⟨fun j => b.valid.tail j,fun _ => (Y.lift _).2⟩
      v.ready y.metal (sparse _) h (unity_fuel (pair π a)).2 (unity_fuel b).2 :)

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
