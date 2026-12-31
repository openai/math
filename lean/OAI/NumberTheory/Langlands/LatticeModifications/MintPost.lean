module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
public import OAI.NumberTheory.Langlands.DG.PostH

/-! # Change of mint -/

@[expose] public section

noncomputable section


-- Control projection costs for nested diagrams.
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Probe

variable {ι σ : Type} [Fintype σ]
  {S : Test ι} {d : σ → ℕ} {s : Lab.Stencil σ ι}

namespace Test

theorem Pencil.light_post [RoofLaw] (P : S.Pencil d s) {M N : Metal}
    (f : M.C ⟶ N.C) :
    f.diag S.T.bar ≫ P.light N = Light.post (P.light M) f :=
  f.diag_pull P.arm.barMap

open CategoryTheory.Functor

theorem post_square {I J : Type} [Category.{0} I] [Category.{0} J]
    {A B U V : I ⥤ J} {a : A = U} {b : B = V} {p : A ⟶ B} {q : U ⟶ V}
    (k : ∀ t, HEq (p.app t) (q.app t)) :
    p ≫ (eqToIso b).hom = (eqToIso a).hom ≫ q := by
  subst U V
  simpa using (NatTrans.ext' (funext fun t => eq_of_heq (k t)) : p = q)

def post_observe (S : Test ι) {A B : DGCat.{0}} (f : A ⟶ B) :
    (f.diag S.T.bar).h ⋙ S.observe B ≅
      S.observe A ⋙ (whiskeringRight ..).obj f.h := by
  refine isoWhiskerRight (DMap.hMk (f.rep.post _)) _ ≪≫ NatIso.ofComponents ?_ ?_
  · intro X
    exact eqToIso (congrArg (S.gen ⋙ ·) (f.rep.comp_h X))
  · intro X Y g
    apply post_square
    intro t
    exact heq_of_eq (atV_post_enh _ _ _)


theorem draws_post
    {M N : Metal} {G : Graph} {R : Roll G S.Packet M.C.Obj} {g}
    (h : (S.portrait M).Draws R g)
    (f : M.C ⟶ N.C) :
    (S.portrait N).Draws (R.post f.h) (g.post (f.diag S.T.bar).h) :=
  ⟨(h.some.post f.h).ofIso (g.postIso (S.post_observe f))⟩

end Test

namespace Studio.Valid

variable [CanvasLaw] {U : Studio ι} {L : Lab ι} {b} (v : U.Valid L b)
  {Y Z : Mint U.heart} {r s' a : ℝ}
  (y : Y.Good r) (z : Z.Good s')
  {f : Y.metal.C ⟶ Z.metal.C}
  (fee : f.Shows Y.metal.price Z.metal.price a)
  (sq : Y.up ⋙ f.h ≅ Z.up)

include v y z sq

theorem shadow_post :
    Nonempty ((U.shadow Y).post (f.diag U.test.T.bar).h ≅ U.shadow Z) := by
  have i := Test.draws_post (v.toCorrect.shadow y) f
  exact (Test.clean v.rich.resolves).unique v.toCorrect.positive
    ⟨i.some.restrict (U.roll.matchPost sq)⟩ (v.toCorrect.shadow z)

omit sq
include fee

theorem diag_shows ⦃p⦄ (hp : p ∈ L.tube) :
    (f.diag U.test.T.bar).Shows
      ((U.test.venue Y.metal.price (v.priced y).feasible).P.price p)
      ((U.test.venue Z.metal.price (v.priced z).feasible).P.price p) a := by
  obtain ⟨_,_,_,_,P,c,_⟩ := v.plank
  obtain ⟨_,u,rfl⟩ := c hp
  have i := P.shines Z.metal v.rich (h := (v.priced z).feasible) v.inside u hp
  apply DMap.shows_of_trans (i.shows z.metal)
  rw [P.light_post,mul_comm]
  exact ((P.shines Y.metal v.rich v.inside u hp).post u y.metal fee).shows z.metal

include sq

theorem look_post (m : Seal.Mode) :
    U.look Y L m ≫ f.diag U.test.T.bar = U.look Z L m :=
  v.ready.unique
    (fun _ hp => m.complete ((v.priced z).complete (v.inside hp)))
    (((v.look m y).post (v.diag_shows y z fee)).of_iso
      (v.shadow_post y z sq).some) (v.look m z)

theorem lamp_post (m : Seal.Mode) (P : U.test.Pencil d s) :
    Light.post (U.lamp L m Y P) f = U.lamp L m Z P := by
  rw [Light.post,Studio.lamp,Studio.lamp,← v.look_post y z fee sq m]
  simp only [Category.assoc,P.light_post]

end Studio.Valid
end OAI.NumberTheory.Langlands.LatticeModifications
