module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Stereoscope
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Pane

/-! # Through-billing a prism -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


section
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records) (z : Seal.Mode)

abbrev tab := (t.venue U F a m z).defer F.cone (railPath F)
abbrev pour := (t.venue U F a m z).delay F.cone (railPath F)

variable {t U F a m z}
  {c : Seal.Mode} (F₀ : (x.venue U c F m).C ⟶ (tab t U F a m z).C)

abbrev Billed := (x.scene U F m).Ticket c (t.venue U F a m z) (railPath F)
  (t.gadget U F a m z).g 1 F₀

abbrev Voucher := ((x.scene U F m).gen c).post F₀.h ≅
  (t.gadget U F a m z).g.post (pour t U F a m z).h

end

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {c z : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

abbrev frameMark
    (v : Monocle t U F a m)
    (S : (t.bill U F a m).studio.Sightline (wedge F a).cone z (v.mint Y))
    (w : (t.scene U F a m).seed.Obj) (p : (t.bill U F a m).test.Packet)
    (l : (t.bill U F a m).roll.live w p)
    (h : Valuable (m.station U F) (XP.head F a) ((t.bill U F a m).plate w p.val)) :=
  (Studio.Sightline.iso S w p l).hom ≫ Y.up.map (v.ι h)


variable (k : Stereoscope t U F a m d) (v : Monocle t U F a m)
  (S : (bare x U F m).studio.Sightline F.cone c Y)
  (S' : (t.bill U F a m).studio.Sightline (wedge F a).cone z (v.mint Y))
  {F₀ : (x.venue U c F m).C ⟶ (tab t U F a m z).C}
  (V : Voucher F₀)

set_option backward.isDefEq.lazyProjDelta false in
structure Iris (i : Line ℚ d) (g : (tab t U F a m z).C.Obj ⥤ (silver Y.metal).C.Obj) where
  toBare : F₀.h ⋙ g ≅
    (bare x U F m).studio.seen F.cone c Y (k.point i) ⋙ (silverIn Y.metal).h
  toPaid : (pour t U F a m z).h ⋙ g ≅
    (t.bill U F a m).studio.seen (wedge F a).cone z (v.mint Y) (k.point' i) ⋙ (silverIn Y.metal).h
  square (w) (l : (bare x U F m).roll.live w (k.point i)) :
    let w' := (t.entrance U F a m).obj w
    ∃ (l' : (t.bill U F a m).roll.live w' (k.point' i)), ∃ h : Valuable (m.station U F) (XP.head F a) (k.slot w i),
      toBare.hom.app (((x.scene U F m).gen c).obj w) ≫
        (silverIn Y.metal).h.map (mark U F m c Y S w _ l (v.ok h)) =
      (g).map (V.hom.app w) ≫ toPaid.hom.app _ ≫
        (silverIn Y.metal).h.map (frameMark v S' w' _ l' h)


/-- Single-axis applications use a stencil `b` along the distinguished
axis of the full stereoscope; if the paid ribbon uses the same packet
at some line point as the stereoscope, that suffices. -/
class IrisAPI : Prop where
  focus [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T}
    {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
    {c z : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
    {σ : Type} [Fintype σ] {d : σ → ℕ}
    (k : Stereoscope t U F a m d) (v : Monocle t U F a m)
    (S : (bare x U F m).studio.Sightline F.cone c Y)
    (S' : (t.bill U F a m).studio.Sightline (wedge F a).cone z (v.mint Y))
    {F₀ : (x.venue U c F m).C ⟶ (tab t U F a m z).C}
    (V : Voucher F₀)
    {b s} (hb : t.Backed U F a m b s) {r : ℝ} (y : Y.Good r) (bill : Billed F₀)
    {τ : Type} [Fintype τ] {d' : τ → ℕ}
    {a₀ : Stencil τ F} {b₀ : Stencil τ (Option F)}
    (P : (t.bill U F a m).test.Pencil d' b₀)
    (route : ∀ w, b₀.route w = railPath F (a₀.route w))
    (soft : ∃ w, a₀.Soft F.cone w) :
      ∃ j : Light (tab t U F a m z).C (silver Y.metal) d',
        Light.Shines j F.cone a₀ (tab t U F a m z).P.price r ∧
        ∀ u i, P.f.obj u = k.point' i →
          Nonempty (Iris k v S S' V i (Light.trace j u))

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
