module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Tick
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Dock

/-!
# Positive-test semantics, transverse pullbacks and scalar slicing

Rules for arrows into a seed in the bare venue, seen on every
sufficiently high packet as the monic of a particular
plate.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe Filter
open Supply PIT Emission Oriel
open scoped Ac

section
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {c : Seal.Mode}
  {w : (x.scene U F m).seed.Obj}

abbrev Eyed.claim (e : Eyed U F m c w) (P : Paint x m) : Sb e.vault :=
  (step x U).sub _ (P.claim e.rcp)

def Eyed.Shows (e : Eyed U F m c w) (P : Paint x m)
    {X : (x.venue U c F m).C.Obj}
    (f : X ⟶ ((x.scene U F m).gen c).obj w) : Prop :=
  Same (e.seen.map f ≫ e.mark) (e.Y.up.map (e.claim P).incl)

variable (U F m c w)

/-- All tests of sufficiently high total width see this
arrow into the seed as the indicated inclusion in the heart. -/
def Pos (P : Paint x m) {X : (x.venue U c F m).C.Obj}
    (f : X ⟶ ((x.scene U F m).gen c).obj w) : Prop :=
  ∀ᶠ q in upper F, ∀ e : Eyed U F m c w, e.qty = q → e.Shows P f

/-- Just one successful rank-one reading for each high width,
and with just *one* mint (shared across widths). -/
def Once (P : Paint x m) {X : (x.venue U c F m).C.Obj}
    (f : X ⟶ ((x.scene U F m).gen c).obj w) : Prop :=
  ∃ Y, ∀ᶠ q in upper F, ∃ e : Eyed U F m c w,
    e.Y = Y ∧ e.qty = q ∧ (bare x U F m).test.rank e.p = 1 ∧ e.Shows P f

structure Active : Prop where
  alive : ∀ᶠ q in upper F, ∃ e : Eyed U F m c w, e.qty = q ∧
    (bare x U F m).test.rank e.p = 1
  tests : ∀ᶠ q in upper F, ∀ p : (bare x U F m).test.Packet,
    (port U F m w p).tag.width = q →
    ∃ e : Eyed U F m c w, e.p = p
  id : Pos U F m c w ⊤ (𝟙 _)
  twin {P Q X} {f : X ⟶ ((x.scene U F m).gen c).obj w} :
    Pos U F m c w P f → Twin (m.station U F) P Q → Pos U F m c w Q f
  same {P Q X Y} {f : X ⟶ ((x.scene U F m).gen c).obj w} {g : Y ⟶ _} :
    Pos U F m c w P f → Pos U F m c w Q g → Twin (m.station U F) P Q → Same f g
  leads {P Q X Y} {f : X ⟶ ((x.scene U F m).gen c).obj w} {g : Y ⟶ _} :
    Pos U F m c w P f → Pos U F m c w Q g → Below (m.station U F) P Q → Leads f g
  meet {P Q X Y} {f : X ⟶ ((x.scene U F m).gen c).obj w} {g : Y ⟶ _} :
    Pos U F m c w P f → Pos U F m c w Q g → Below (m.station U F) ⊤ (P ⊔ Q) →
    ∃ Z, ∃ h : Z ⟶ _, Pos U F m c w (P ⊓ Q) h ∧
      Dock (C := (x.venue U c F m).C.triCat) h f g
  step {P X} {f : X ⟶ ((x.scene U F m).gen c).obj w} {τ υ : Scalars (x.lamp m)} :
    Pos U F m c w P f → Compat (m.station U F) τ → Compat (m.station U F) υ →
    Tick U F m c w τ → Tick U F m c w υ →
    Twin (m.station U F) (P.push τ) (P ⊓ (⊥ : Paint x m).pull υ) →
    Twin (m.station U F) (P.push υ) (P ⊓ (⊥ : Paint x m).pull τ) →
    ∃ Y Z, ∃ i : Y ⟶ X, ∃ j : Z ⟶ X,
      (Pos U F m c w (P.push τ) (i ≫ f) ∧ Pos U F m c w (P.push υ) (j ≫ f)) ∧
      ∃ p : X ⟶ Z, ∃ q : X ⟶ Y,
        (x.venue U c F m).C.triCat.tri i p ∧ (x.venue U c F m).C.triCat.tri j q
  carve {P b s X} {f : X ⟶ ((x.scene U F m).gen c).obj w} :
    Carve U b s c F m w P f → Pos U F m c w P f
  once {P X Y} {f : X ⟶ ((x.scene U F m).gen c).obj w} {g : Y ⟶ _} :
    Pos U F m c w P f → (Pos U F m c w P g ↔ Once U F m c w P g)

end

class API : Prop where
  active [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {t : XP.Narrow x} {U F a m b s} :
    t.Backed U F a m b s →
    ∀ (c : Seal.Mode) (w : (x.scene U F m).seed.Obj), Active U F m c w

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
