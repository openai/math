module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pose
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Spread
public import OAI.NumberTheory.Langlands.Price.Display
public import OAI.NumberTheory.Langlands.AF.Untri

/-!
# Place a grid along a spread
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

universe u u'

variable {S E R : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
    [Tensor R] [Abel R] [Measured R]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}


namespace Spread

variable {v w : Venue.{u} d r} {go : AF v.cat.ac w.cat.ac} {t : Tax R S}
    (p : Spread v w go) (P : Price v.cat) (x : Pose t w)


abbrev display (i) := p.read (x.idx i)

/-- Place by precomposition of the views, keeping the wires and
the wire actions literally. -/
abbrev place : Pose t v where
  shape := x.shape
  slot i := ⟨p.pick (x.idx i), x.wire i, (x.twist i).trans (p.gauge (x.idx i))⟩
  price := P
  edge := x.edge
  move j k := (p.display x _).hom.seq (((x.move j k).pre go).seq (p.display x _).inv)

/-- Identification on the seed. -/
abbrev reveal (i) (a : R) :=
  ((p.display x i).app (v.hall.w (t a))).trans
    ((w.hall.view (x.idx i)).iso (p.seed.app (t a)))

set_option backward.isDefEq.respectTransparency.types false in
lemma place_compare (i) (a : R) :
    (((p.place P x).compare i).app a).hom ≫ₐ (p.reveal x i a).hom =
      ((x.compare i).app a).hom := by
  change (F.map _ ≫ₐ
      A.wr ((x.twist i).hom ≫ₐ (p.gauge (x.idx i)).hom) (t a) ≫ₐ
      ((v.hall.atom _).run _).hom) ≫ₐ
      ((p.read _).app _).hom ≫ₐ (w.hall.view _).map (p.seed.app _).hom = _
  simp only [A.wr_seq, Mor.seq_assoc]
  rw [p.spectate]
  rfl

lemma display_move (j k) (a : v.cat.ac) :
    ((p.place P x).move j k).app a ≫ₐ ((p.display x _).app a).hom =
    ((p.display x _).app a).hom ≫ₐ (x.move j k).app (go a) := by
  change (_ ≫ₐ _ ≫ₐ ((p.display x _).app a).inv) ≫ₐ _ = _
  erw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma reveal_move (j k) (a : R) :
    ((p.place P x).move j k).app (v.hall.w (t a)) ≫ₐ (p.reveal x _ a).hom =
    (p.reveal x _ a).hom ≫ₐ (x.move j k).app (w.hall.w (t a)) := by
  simp only [reveal,IsoA.trans_hom,AF.iso_hom]
  erw [← Mor.seq_assoc, display_move, Mor.seq_assoc, ← (x.move j k).natural,
    Mor.seq_assoc]
  rfl

open _root_.CategoryTheory

private abbrev projection (hp : P.Display x.price go.untri) (f : Projector x.screen) :
    Projector (p.place P x).screen where
  cat := f.cat
  price := f.price
  proj := go.untri ⋙ f.proj
  exact := hp.exact.comp f.exact
  screen := f.screen
  compare i := (p.display x i).trans ((f.compare i).pre go)
  edge j k a := by
    change ((p.place P x).move j k).app a ≫ₐ
      ((p.display x _).app a).hom ≫ₐ ((f.compare _).app (go a)).hom =
      (((p.display x _).app a).hom ≫ₐ ((f.compare _).app (go a)).hom) ≫ₐ _
    erw [← Mor.seq_assoc, display_move, Mor.seq_assoc, f.edge, Mor.seq_assoc]
    rfl

theorem place_good (hp : P.Display x.price go.untri)
    (enh : ∃ D : DG.DGCat.{0}, ∃ _ : DG.Stable D, D.triCat = v.cat)
    (hx : x.Good) : (p.place P x).Good where
  projects := by
    obtain ⟨f,hf⟩ := hx.projects.exists_sound
    exact ⟨enh, hx.projects.ok, projection p P x hp f, {
      model := hf.model
      above h := hf.above (hp.ge_iff.mpr h)
      below h := hf.below (hp.low h)
      mass X := by
        show _ ≤ _ * P.mass X
        rw [← hp.mass]
        exact hf.mass _
      mass' X := by
        show P.mass X ≤ _
        rw [← hp.mass]
        exact hf.mass' _
      observed i X := by
        show _ ≤ _ * P.mass X
        rw [← hp.mass]
        exact hf.observed _ _
    }⟩
  edge a j k := by
    apply (p.reveal x (x.shape.atTerm j (k+1)) a).hom_monic.cancel.mp
    erw [Mor.seq_assoc, reveal_move, ← Mor.seq_assoc, p.place_compare P x, hx.edge,
      Mor.seq_assoc, p.place_compare P x]
    rfl

variable {v' w' : Venue.{u'} d r} {go' : AF v'.cat.ac w'.cat.ac}
    (q : Spread v' w' go') (Q : Price v'.cat) (y : Pose t w')
    {M : Type} {k : Imprint x.wire y.wire M}


variable {p q x y}

theorem Paired.place {c : Deal v.hall v'.hall M} {b : Deal w.hall w'.hall M}
    (h : p.Paired q c b) (f : x.Paired y k b) :
    (p.place P x).Paired (q.place Q y) k c where
  test i j ω := (f.test i j ω).trans (h.test _ _ _)
  mass i j := (f.mass i j).trans (h.mass _ _)

end Spread
end OAI.NumberTheory.Langlands.LatticeModifications.Currency
