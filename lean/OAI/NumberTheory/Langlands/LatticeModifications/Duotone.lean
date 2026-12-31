module

public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Operator
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CoeffProof

/-!
# Comparing two drum layers

Given a common display into another metal compatible over the
heart, compare the entire workshop look (not just fares).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Probe

variable {ι : Type}

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.lazyProjDelta false in
private def listen (S : Test ι) {C D : DGCat.{0}} (f : C ⟶ D) :
    (f.diag S.T.bar).h ⋙ S.observe D ≅
      S.observe C ⋙ (Functor.whiskeringRight ..).obj f.h := by
  have h : f.diag S.T.bar = DMap.mk (f.rep.post _) := by
    rw [← DMap.diag_mk, DMap.mk_rep]
  rw [h]
  refine Functor.isoWhiskerRight (DMap.hMk _) _ ≪≫ NatIso.ofComponents ?_ ?_
  · intro X
    exact eqToIso (congrArg (S.gen ⋙ ·) (DGCat.Obj.comp_h f.rep X))
  · intro X Y g
    ext t
    simp
    change atV ((f.rep.post _).h.map g) _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    exact atV_post_enh _ _ _

namespace Studio.Valid

variable [CanvasLaw]
    {U : Studio ι} {L : Lab ι} {b : ℕ} (v : U.Valid L b)
    {A B : Mint U.heart} {N : Metal} {r : ℝ}
    {f : A.metal.C ⟶ N.C} {g : B.metal.C ⟶ N.C}

include v

private lemma hears (a : A.Good r) (f : A.metal.C ⟶ N.C) :
    (U.test.portrait N).Draws (U.roll.post (A.up ⋙ f.h))
      ((U.shadow A).post (f.diag U.test.T.bar).h) := by
  obtain ⟨k⟩ := v.toCorrect.shadow a
  exact ⟨(k.post f.h).ofIso ((U.shadow A).postIso (listen U.test f))⟩

private lemma shadows (a : A.Good r) (d : B.Good r)
    (ef : f.Shows A.metal.price N.price 1)
    (i : A.up ⋙ f.h ≅ B.up ⋙ g.h) :
    Nonempty ((U.shadow A).post (f.diag U.test.T.bar).h ≅
      (U.shadow B).post (g.diag U.test.T.bar).h) := by
  have p := v.toCorrect.positive (Y := A)
  have x := v.hears a f
  apply (Test.clean v.rich.resolves).unique (R := U.roll.post (A.up ⋙ f.h)) _ x
  · obtain ⟨y⟩ := v.hears d g
    exact ⟨y.restrict (U.roll.matchPost i.symm)⟩
  · refine ⟨p.live, fun z => ?_⟩
    obtain ⟨a, b⟩ := p.ok z
    have t := DMap.shows_one.mp ef
    exact ⟨t.high a, t.low b⟩

variable [Test.OperatorLaw]

variable (m : Seal.Mode)

private lemma listens (n : N.Good) (a : A.Good r) (e : f.Shows A.metal.price N.price 1) :
    (U.stage L).At m
      (U.test.venue N.price (v.rich.priced n.complete).feasible).P.price
      ((U.shadow A).post (f.diag U.test.T.bar).h) (r * 1)
      (U.look A L m ≫ f.diag U.test.T.bar) := by
  apply (v.look m a).post
  have t := Test.coeff_show v.rich A.metal N f (v.priced a).feasible
    (v.rich.priced n.complete).feasible a.metal.complete n.complete e
  intro z hz
  exact t.shows ⟨v.rich.finite, _, (v.priced a).bench⟩
    ⟨v.rich.finite, _, (v.rich.priced n.complete).bench⟩
    (v.inside hz)

theorem duotone (a : A.Good r) (d : B.Good r) (n : N.Good)
    (ef : f.Shows A.metal.price N.price 1)
    (eg : g.Shows B.metal.price N.price 1)
    (i : A.up ⋙ f.h ≅ B.up ⋙ g.h) :
    U.look A L m ≫ f.diag U.test.T.bar = U.look B L m ≫ g.diag U.test.T.bar := by
  have x := v.listens m n a ef
  have y := v.listens m n d eg
  obtain ⟨j⟩ := v.shadows a d ef i
  exact v.ready.unique
    (fun _ hz => m.complete ((v.rich.priced n.complete).complete (v.inside hz)))
    ⟨⟨x.gen.some ≪≫ j⟩, x.shows⟩ y

theorem both (a : A.Master) (d : B.Good 1) :
    ∃ (N : Metal) (_ : N.Good) (f : A.metal.C ⟶ N.C) (g : B.metal.C ⟶ N.C),
      A.metal.price.Display N.price f.h ∧
      B.metal.price.Display N.price g.h ∧
      ∀ p,
        (U.look A L m ≫ (U.test.atPacket _ p).arr) ≫ f =
        (U.look B L m ≫ (U.test.atPacket _ p).arr) ≫ g := by
  obtain ⟨N,n,f,g,e,k,⟨i⟩⟩ := a.common d
  refine ⟨N, n, f, g, DMap.shows_one.mp e, DMap.shows_one.mp k, fun p => ?_⟩
  have t := v.duotone m a.toGood d n e k i
  dsimp only [Test.atPacket]
  rw [Category.assoc, Category.assoc, ← DMap.diag_vert, ← DMap.diag_vert,
      ← Category.assoc, ← Category.assoc]
  rw [t]

end Studio.Valid
end OAI.NumberTheory.Langlands.LatticeModifications
