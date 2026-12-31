module

public import OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail

/-! Pullbacks over endpoints for setting up rails. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Railway
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : E ≃ E}
  {a t l : ℕ} {w u v : List (Step n E)}

variable (p k n E σ a l)
def rimX : (ball p k n E a).space ⟶ latSpace p k n E ×ₛ latSpace p k n E :=
  prod.lift ((ball ..).ι ≫ latSpace.F _ _ _ 1 σ) (ball ..).ι

def rimA : isoJet p k n E l ⟶ latSpace p k n E ×ₛ latSpace p k n E :=
  prod.lift (isoJet.src .. ≫ latSpace.F _ _ _ 1 σ) (isoJet.tgt ..)

variable {n E} (w)

lemma cartX :
    IsPullback (bounded.path p k σ w a) (bounded.last ..) (chain.ends ..) (rimX (σ := σ) ..) := by
  refine isPullback_of_app (Space.hom_ext fun _ y =>
    Prod.ext (marked.isMarked y.val).equation rfl)
    (fun _ _ _ h _ => Subtype.ext (Subtype.ext h)) ?_
  intro A x y e
  have t : x.tgt = y.val := congrArg Prod.snd e
  have s : x.src = (latSpace.F _ _ _ 1 σ).app x.tgt := by rw [t]; exact congrArg Prod.fst e
  have hy : (ball p k n E a).mem x.tgt := t.symm ▸ y.property
  exact ⟨⟨⟨x,⟨s,a,hy⟩⟩,hy⟩,rfl,Subtype.ext t⟩

lemma cartA :
    IsPullback (returnLeg.path w l (latSpace.F p k n 1 σ) (𝟙 _))
      (returnLeg.clutch ..) (chain.ends ..) (rimA (σ := σ) ..) := by
  refine isPullback_of_app (Space.hom_ext fun _ x =>
    Prod.ext (x.src.trans (congrArg _ x.start.symm)) x.finish.symm) ?_ ?_
  · intro A x y h e
    exact returnLeg.ext (x.start.symm.trans ((congrArg _ e).trans y.start)) h e
  · intro A x y e
    exact ⟨⟨_,x,y,congrArg Prod.fst e,rfl,(congrArg Prod.snd e).symm⟩,rfl,rfl⟩

variable {p k σ a l w} {T I Y : Space k}
    {beam : I ⟶ T} {tie : Y ⟶ T}
    {leg : T ⟶ chain p k w} {arm : I ⟶ uAtlas p k σ w l}
    {stop : Y ⟶ bounded p k σ w a}
    {leg' : T ⟶ chain p k u} {arm' : I ⟶ uAtlas p k σ u l}

lemma crossover (h : IsPullback beam arm leg (returnLeg.path ..))
    (e : leg ≫ chain.ends .. = leg' ≫ chain.ends ..)
    (c : arm ≫ returnLeg.clutch .. = arm' ≫ returnLeg.clutch ..)
    (g : beam ≫ leg' = arm' ≫ returnLeg.path ..) :
    IsPullback beam arm' leg' (returnLeg.path ..) :=
  .of_bot (by rw [← e,← c]; exact h.paste_vert (cartA ..)) g (cartA ..)


variable (h : IsPullback tie stop leg (bounded.path ..))
    (e : leg ≫ chain.ends .. = leg' ≫ chain.ends ..)

def cross : Y ⟶ bounded p k σ u a :=
  (cartX ..).lift (tie ≫ leg') (stop ≫ bounded.last ..) (by
    rw [Category.assoc,← e]
    exact (h.paste_vert (cartX ..)).w)

lemma cross_cart :
    IsPullback tie (cross h e) leg' (bounded.path ..) :=
  .of_bot (by rw [cross,(cartX ..).lift_snd,← e]; exact h.paste_vert (cartX ..))
    ((cartX ..).lift_fst ..).symm (cartX ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Railway
