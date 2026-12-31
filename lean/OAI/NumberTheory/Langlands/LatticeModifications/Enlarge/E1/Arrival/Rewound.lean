module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Arrival
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Posted.Read

/-!
# Splicing Read/Watch pins
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Arrival

open _root_.CategoryTheory DG Licence Lab
open scoped Ac
set_option autoImplicit false
-- reduce defeq costs
set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} [Fintype ι] {U : Studio ι}
variable {V : (orthant ι).Venue} {g : U.seed.Rep V.C.Obj}
variable {m : Seal.Mode} {d : ι → ℕ} {s : Stamp U} {p : Posted s (orthant ι) m V g}
variable (r : Arrival d p)

abbrev there := p.reread r.good r.matchesRaw r.pin r.a.Y r.w

abbrev back : Watch d r.endpoint.Y.metal (U.roll.post r.endpoint.Y.up) V.P.price g :=
  p.rewind r.there

/-- Given a comparison with evaluations at the rewound Watch, through the common mint,
compare to the Arrival. -/
abbrev ahead {F} {t} (i : F ≅ r.back.seen t) :
    F ≅ p.send.h ⋙ r.w.seen t :=
  i ≪≫ p.isoSeen r.there t

variable {F G : V.C.Obj ⥤ r.a.Y.metal.C.Obj} {t u : U.test.Packet}

lemma ahead_arrow (i : F ≅ r.back.seen t) (j : G ≅ r.back.seen u)
    (v : t ⟶ u) (X) {h : F.obj X ⟶ G.obj X}
    (eq : h ≫ j.hom.app X =
      i.hom.app X ≫ ((U.test.observe _).obj (r.back.view.h.obj X)).map v) :
    h ≫ (r.ahead j).hom.app X =
      (r.ahead i).hom.app X ≫
        ((U.test.observe _).obj (r.w.view.h.obj (p.send.h.obj X))).map v := by
  change h ≫ j.hom.app X ≫ _ = (_ ≫ _) ≫ _
  erw [← Category.assoc, eq, Category.assoc]
  rw [Category.assoc]
  exact congrArg (i.hom.app X ≫ ·) (((p.isoView r.there).hom.app X).naturality v)

lemma ahead_back (i : F ≅ r.back.seen t) (k l) :
    (r.ahead i).hom.app (g.obj k) ≫ (r.there.iso k t l).hom =
      i.hom.app (g.obj k) ≫ (r.back.iso k t l).hom :=
  Category.assoc ..

/-- Frame on Arrival equals frame via Read followed by our settlement. -/
lemma read_frame (k t l) :
    (r.frame k t l).hom =
      r.endpoint.toMeasure.h0.map (r.there.iso k t l).hom ≫ₐ
        (r.endpoint.toMeasure.settle.app _).hom := by
  let o := r.raw k t l
  let b := r.w.iso _ t (r.good.live l)
  let a := (r.w.seen t).mapIso (r.pin.atObj k)
  change r.a.h0.map a.hom ≫ₐ (r.a.h0.map b.hom ≫ₐ (r.a.settle.app _).hom) ≫ₐ
      r.a.loc.map o.hom =
    r.a.h0.map (a.hom ≫ₐ b.hom ≫ₐ r.a.Y.rise.map o.hom) ≫ₐ (r.a.settle.app _).hom
  erw [AF.map_seq, AF.map_seq, Mor.seq_assoc, ← r.a.settle.natural o.hom]
  rw [Mor.seq_assoc, Mor.seq_assoc]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Arrival
