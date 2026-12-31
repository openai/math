module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Bifocal

/-! # Looking through both sides of an eye-piece -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe
open CategoryTheory.Functor

-- Projection composites of lights and frames.
set_option backward.isDefEq.lazyProjDelta false

variable {σ : Type} {d : σ → ℕ}
variable {C D : DGCat.{0}} {G : Graph}
variable {M N : Metal} {R : Roll G (Line ℚ d) M.C.Obj} {g : G.Rep C.Obj}
variable {e : M.C ⟶ N.C} {l : Light C M d} {j : Light D N d} {p : C ⟶ D}

private theorem adapt (x : Light.Frame l R g)
    (h : p ≫ j = Light.post (N := N) l e) :
    ∃ y : Light.Frame j (R.post e.h) (g.post p.h), ∀ t,
      ∃ i : p.h ⋙ Light.trace j t ≅ Light.trace l t ⋙ e.h,
        ∀ w (u : R.live w t),
          (y.iso w t u).hom = i.hom.app (g.obj w) ≫ e.h.map (x.iso w t u).hom := by
  let v := isoWhiskerRight ((p.hComp j).symm ≪≫
    eqToIso (congrArg DMap.h h)) (N.portrait d).view
  refine ⟨(x.fpost (N := N) e).ofIso (g.postIso v), fun t => ?_⟩
  let z := isoWhiskerRight v ((evaluation ..).obj t)
  exact ⟨z ≪≫ Light.tracePost (N := N) l e t, fun w u => (Category.assoc ..).symm⟩

variable [Fintype σ] [SealLaw] [ComparisonAPI] [PrismLaw] [PackLaw]
variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
variable {F : (A.sec m).C ⟶ D} {k : Light (A.sec m).C M d}
variable {R : Roll A.seed (Line ℚ d) M.C.Obj} {g : A.seed.Rep C.Obj}
variable {s : Stencil σ ι} {r r' : ℝ}

theorem both
    (v : A.Ready) (gm : M.Good) (gn : N.Good) (pos : (M.portrait d).Positive R)
    (x : Light.Frame k R (A.gen m)) (y : Light.Frame l R g)
    (vch : (A.gen m).post F.h ≅ g.post p.h)
    (h : p ≫ j = Light.post (N := N) l e)
    (ge : e.Shows M.price N.price 1)
    (c : s.Covers L) (gk : Light.Shines k L s (A.sec m).P.price r)
    (gf : Light.Shines (F ≫ j) L s (A.sec m).P.price r')
    (t) :
    ∃ (z : F.h ⋙ Light.trace j t ≅ Light.trace k t ⋙ e.h)
      (i : p.h ⋙ Light.trace j t ≅ Light.trace l t ⋙ e.h),
      ∀ w (u : R.live w t),
        z.hom.app ((A.gen m).obj w) ≫ e.h.map (x.iso w t u).hom =
        (Light.trace j t).map (vch.hom.app w) ≫
          i.hom.app (g.obj w) ≫ e.h.map (y.iso w t u).hom := by
  obtain ⟨y',hy⟩ := adapt y h
  obtain ⟨i,hi⟩ := hy t
  obtain ⟨sq⟩ := v.lampSquare gn vch (positive_post (N := N) pos ge)
    (x.fpost (N := N) e) y' c (gk.post (N := N) gm ge) gf
  refine ⟨sq.line t ≪≫ Light.tracePost (N := N) k e t, i, fun w u => ?_⟩
  exact (Category.assoc ..).trans ((sq.line_sq w t u).trans (congrArg (_ ≫ ·) (hi w u)))

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
