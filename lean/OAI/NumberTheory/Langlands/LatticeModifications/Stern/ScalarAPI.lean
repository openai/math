module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.API

/-! # Supplement: scalar maps across slits -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe Filter
open Supply PIT Emission Oriel
open scoped Ac

section
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {c : Seal.Mode}
  {w : (x.scene U F m).seed.Obj}

variable (U F m c w)

/-- This arrow realizes the scalar (predicate of `Tick`). -/
def Ticks (τ : Scalars (x.lamp m)) (z : ((x.scene U F m).gen c).obj w ⟶ ((x.scene U F m).gen c).obj w) :=
  ∀ᶠ q in upper F, ∀ e : Eyed U F m c w, e.qty = q →
    e.seen.map z ≫ e.mark = e.mark ≫ e.Y.up.map (e.scalar τ)

structure ScalarActive : Prop where
  unique {τ z v} : Ticks U F m c w τ z → Ticks U F m c w τ v → z = v
  step {P X} {f : X ⟶ ((x.scene U F m).gen c).obj w} {τ υ : Scalars (x.lamp m)} {z v} :
    Pos U F m c w P f → Compat (m.station U F) τ → Compat (m.station U F) υ →
    Ticks U F m c w τ z → Ticks U F m c w υ v →
    Twin (m.station U F) (P.push τ) (P ⊓ (⊥ : Paint x m).pull υ) →
    Twin (m.station U F) (P.push υ) (P ⊓ (⊥ : Paint x m).pull τ) →
    ∃ Y Z, ∃ i : Y ⟶ X, ∃ j : Z ⟶ X,
      (Pos U F m c w (P.push τ) (i ≫ f) ∧ Pos U F m c w (P.push υ) (j ≫ f)) ∧
      ∃ p : X ⟶ Z, ∃ q : X ⟶ Y,
        (x.venue U c F m).C.triCat.tri i p ∧ (x.venue U c F m).C.triCat.tri j q ∧
          f ≫ z = q ≫ i ≫ f ∧ f ≫ v = p ≫ j ≫ f


end

class ScalarAPI : Prop where
  active [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {t : XP.Narrow x} {U F a m b s} :
    t.Backed U F a m b s →
    ∀ (c : Seal.Mode) (w : (x.scene U F m).seed.Obj), ScalarActive U F m c w

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
