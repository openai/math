module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Split
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Find

/-! # High test filter and what it needs to reflect -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe Filter
open Supply PIT Emission Oriel
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {c : Seal.Mode}
  {w : (x.scene U F m).seed.Obj}

variable (U F m c w)

def high : Filter (Eyed U F m c w) :=
  comap Eyed.qty (upper F)

variable {U F m c w} in
theorem high_iff {p : Eyed U F m c w → Prop} :
    (∀ᶠ e in high U F m c w, p e) ↔
      ∀ᶠ q in upper F, ∀ e, e.qty = q → p e :=
  eventually_comap

abbrev seed := ((x.scene U F m).gen c).obj w

variable {U F m c w} in
structure Eyed.Rates (e : Eyed U F m c w) : Prop extends
    RatesHere F e.qty e.claim where
  push (P) {τ} : Compat (m.station U F) τ →
    e.claim (P.push τ) = (e.scalar τ).push (e.claim P)
  ker {τ} : Compat (m.station U F) τ →
    e.claim ((⊥ : Paint x m).pull τ) = (e.scalar τ).ker

structure Reflects : Prop where
  leads {X Y Z : (x.venue U c F m).C.Obj} {f : X ⟶ Z} {g : Y ⟶ Z} :
    (∀ᶠ e in high U F m c w,
      e.Y.metal.ok (e.seen.obj X) ∧ Green e.Y.metal (e.seen.map g) ∧
      Leads (e.seen.map f) (e.seen.map g)) → Leads f g
  same {X Y Z : (x.venue U c F m).C.Obj} {f : X ⟶ Z} {g : Y ⟶ Z} :
    (∀ᶠ e in high U F m c w,
      Green e.Y.metal (e.seen.map g) ∧ Same (e.seen.map f) (e.seen.map g)) → Same f g
  split {X : (x.venue U c F m).C.Obj} {d d' : X ⟶ X} :
    (∀ᶠ e in high U F m c w, e.Y.metal.ok (e.seen.obj X) ∧
      Split e.Y.metal.C.triCat (e.seen.map d) (e.seen.map d')) →
    Split (x.venue U c F m).C.triCat d d'

structure Buoy : Prop extends Reflects U F m c w where
  rates (e : Eyed U F m c w) : e.Rates

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
