module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-!
# Boost via sale
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory DG Lab

lemma Scene.At.checkout_square [SealLaw]
    {ι κ : Type} {L : Lab ι} {M : Lab κ}
    {A B : Scene L} {C D : Scene M}
    {a : A.seed.Map B.seed} {b : C.seed.Map D.seed}
    {x : A.seed.Map C.seed} {y : B.seed.Map D.seed}
    {m n : Seal.Mode} {f g} {r s}
    (h : A.At m (B.sec m).P.price ((B.gen m).pre a) r f)
    (k : C.At n (D.sec n).P.price ((D.gen n).pre b) s g)
    (e : a.comp y = x.comp b) (z : A.Ready) :
    A.CheckAcross m ((C.gen n).pre x) B m ((D.gen n).pre y) f g := by
  intro V p q i
  apply z.check_of_match
  refine (A.gen m).postIso (f.hComp q) ≪≫ Graph.Rep.isoPost h.gen.some q.h ≪≫
    Graph.Rep.isoPre i a ≪≫ ?_ ≪≫
    Graph.Rep.isoPost (Graph.Rep.isoPre k.gen.some.symm x) p.h ≪≫
    (((C.gen n).pre x).postIso (g.hComp p)).symm
  exact eqToIso (congrArg (((D.gen n).post p.h).pre) e)

lemma box_width_comm {P Q G H : Graph} (x : P.Map Q) (y : G.Map H) :
    (x.box (.id G)).comp ((Graph.Map.id _).box y) =
    ((Graph.Map.id _).box y).comp (x.box (.id H)) := by
  rw [Graph.Map.box_comp,Graph.Map.box_comp]
  rfl

namespace XP

open PIT Supply Emission

variable [Serre.Available.{0}]
  {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
  {S : Theme I} {x : Years K S}
  {F : Face} {a : ℚ} {m n : S.Records}
  {b : x.Buttons} {s : ℕ → ℕ} {t : Narrow x}
  {c z : Seal.Mode} {r : ℝ}
  {G : (t.venue U F a m z).C ⟶ (t.venue U F a n z).C}

def StepAt (e : (x.stage U).Includes F m F n) (r : ℝ)
    (G : (t.venue U F a m z).C ⟶ (t.venue U F a n z).C) :=
  (t.scene U F a m).At z (t.venue U F a n z).P.price
    (((t.scene U F a n).gen z).pre (e.seeds (head F a).eff)) r G

lemma StepAt.carries {e} (h : StepAt e r G) :
    BP.Carries (t.gadget U F a m z) (t.gadget U F a n z) G := by
  rintro _ _ ⟨x,y,p,rfl,rfl⟩
  refine ⟨_,_,?_,⟨Graph.Rep.isoAt h.gen.some x⟩,⟨Graph.Rep.isoAt h.gen.some y⟩⟩
  refine ⟨_,_,?_,rfl,rfl⟩
  exact congrArg e.graph.obj p

namespace Boost

variable [DayLaw] (g : Boost U b s F a t m n r)
include g

lemma sale (c) : (x.stage U).Admission c F m F n r :=
  (g.left.choose_spec.age.sale c g.right.choose_spec.age g.aug).admit

lemma includes : (x.stage U).Includes F m F n :=
  (g.sale .direct).includes

variable [BookLaw] [SealLaw] [Service]

lemma escort (h : StepAt g.includes r G) :
    BP.Escort c (railPath F)
      (t.gadget U F a m z) (t.gadget U F a n z)
      ((bareDepot K c).incl U x F m n) G r := by
  have v := (g.sale c).at_here
  rw [Theme.Show.cast_eq _ _ g.includes] at v
  have l := g.left.valid c z
  refine ⟨l,g.right.valid c z,v.shows,⟨_,h.shows⟩,
    v.checkout_square h ?_ l.ready⟩
  exact box_width_comm g.includes.graph _

lemma forth_step (h : StepAt g.includes r G) :
    BP.Fly c (railPath F) (t.gadget U F a m z) (t.gadget U F a n z)
      ((bareDepot K c).incl U x F m n) r :=
  .forth (g.escort h) h.carries

end Boost

def HasAll (e : (x.stage U).Includes F m F n) (t : Narrow x) (a : ℚ) (z : Seal.Mode) :=
  ∀ y, ∃ v, ∀ j, Nonempty (
    ((t.scene U F a n).gen z).obj (y,j) ≅
    ((t.scene U F a n).gen z).obj ((e.seeds (head F a).eff).obj (v,j)))

omit [Serre.Available.{0}] in
private lemma pull {A B : DGCat.{0}} (g : A ⟶ B) [IsIso g]
    {v : B.Obj} {w} (e : v ≅ g.obj w) :
    Nonempty ((inv g).obj v ≅ w) := by
  refine ⟨(inv g).h.mapIso e ≪≫ ((g.hComp (inv g)).app w).symm ≪≫ ?_⟩
  rw [IsIso.hom_inv_id]
  exact (DMap.hId _).app w

lemma StepAt.carries_inv [IsIso G] {e} (h : StepAt e r G) (j : HasAll e t a z) :
    BP.Carries (t.gadget U F a n z) (t.gadget U F a m z) (inv G) := by
  rintro _ _ ⟨⟨x,k⟩,⟨y,l⟩,p,rfl,rfl⟩
  change x = y at p
  subst y
  obtain ⟨v,g⟩ := j x
  refine ⟨_,_,⟨(v,k),(v,l),rfl,rfl,rfl⟩,pull G ?_,pull G ?_⟩
  · exact (g k).some ≪≫ (Graph.Rep.isoAt h.gen.some (v,k)).symm
  · exact (g l).some ≪≫ (Graph.Rep.isoAt h.gen.some (v,l)).symm

lemma Boost.back_step [DayLaw] [BookLaw] [SealLaw] [Service]
    (g : Boost U b s F a t m n r)
    [IsIso ((bareDepot K c).incl U x F m n)] [IsIso G]
    (h : StepAt g.includes r G) (j : HasAll g.includes t a z) :
    BP.Fly c (railPath F) (t.gadget U F a n z) (t.gadget U F a m z)
      (inv ((bareDepot K c).incl U x F m n)) r⁻¹ :=
  .back (g.escort h) (h.carries_inv j)

end XP
end OAI.NumberTheory.Langlands.LatticeModifications
