module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail.RailGel

/-! # Coherent viewing through rail -/

@[expose] public section

noncomputable section


-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail
open _root_.CategoryTheory Functor DG Pair.Illum Gear

variable {ι : Type} {S T : Test ι} (r : Rail S T)
  [Fintype ι] {d : ι → ℕ} {M : Metal} {C : DGCat.{0}} [Stable C]
  {G : Graph} {R : Roll G S.Packet M.C.Obj} {P : Roll G T.Packet M.C.Obj}
  {p : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj}
  {v : Watch d M R p g} {w : Watch d M P p g}

abbrev Film (v : Watch d M R p g) (w : Watch d M P p g) :=
  v.view.h ≅ w.view.h ⋙ (r.pull M.C).h

def slice (a : r.Film v w) (x : S.Packet) :
    v.seen x ≅ w.seen (r.f.obj x) :=
  isoWhiskerRight
    (isoWhiskerRight a (S.observe M.C) ≪≫ isoWhiskerLeft w.view.h (eqToIso (r.pane M.C)))
    ((evaluation ..).obj x)

/-- There is an enhanced isomorphism of evaluations (interpreted by restriction;
the isomorphism is exhibited on underlying functors with enhancement certificate),
which even after specializing to packets is enhanced and respects positive identifications. -/
def Pan (e : P.via r.f = R) (v : Watch d M R p g) (w : Watch d M P p g) :=
  ∃ a : r.Film v w,
    (ofMap v.view).Gel ((ofMap w.view).seq (ofStrict (r.pull M.C))) a ∧
      ∀ x, (v.gear x).Gel (w.gear (r.f.obj x)) (r.slice a x) ∧
        ∀ j (l : R.live j x) (u : P.live j (r.f.obj x)),
          (r.slice a x).hom.app (g.obj j) ≫ (w.iso j (r.f.obj x) u).hom =
            (v.iso j x l).hom ≫ eqToHom (congrArg (·.obj j x) e.symm)

theorem pan [Probe.ComparisonAPI] [Gels] (e : P.via r.f = R)
    (w : Watch d M P p g) {Q} (b : Charter d T M Q) :
    ∃ v, r.Pan e v w := by
  subst R
  refine ⟨r.back w b,r.followIso w,r.followGel w,fun x =>
    ⟨r.vistaGel w b x,fun j _ _ => (Category.comp_id _).symm⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail

