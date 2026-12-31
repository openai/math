module

public import OAI.NumberTheory.Langlands.Hyper.Cup
public import OAI.NumberTheory.Langlands.Hyper.Pull
import OAI.NumberTheory.Langlands.Hyper.Coherence

/-!
# Products of sections; naturality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}

open scoped TensorProduct

namespace CDGA

variable {V W : CDGA k C}

open H

lemma roof_cup_cls {m n p} (R : Res J L) (f : Cycle R.toCoeff V.coeff m)
    (g : Cycle ((scalars k C).single 0) V.coeff n) (h : Cycle R.toCoeff V.coeff p)
    (e : m+n = p) (eq : ∀ X x, h.app X x = f.app X x * g.app X (.up 1)) :
    V.cup (roof R f) (cls J g) = roof R h := by
  rw [cls,cup_roof,← roof_refine R.insert]
  apply roof_congr e
  intro X x
  have : ((Res.unit k J).dg X).bend m = .id := Grade.pure_zero_scale _
  rw [Cycle.pre_app,LinearMap.comp_apply,Res.insert_app,pair_tmul,this,eq]; rfl

lemma cup_cls {m n p} (f : Cycle (L.single 0) V.coeff m)
    (g : Cycle ((scalars k C).single 0) V.coeff n) (h : Cycle (L.single 0) V.coeff p)
    (e : m+n = p) (eq : ∀ X x, h.app X x = f.app X x * g.app X (.up 1)) :
    V.cup (cls J f) (cls J g) = cls J h :=
  roof_cup_cls (.trivial J L) f g h e eq

namespace Hom

variable (p : V.Hom W)

lemma unit : post p.cycle (V.unit J) = W.unit J := by
  rw [CDGA.unit,post_roof,CDGA.unit]
  congr 1
  apply Cycle.scalars_ext
  intro X
  rw [Cycle.comp_app,LinearMap.comp_apply,one_app,cycle_apply,map_one]
  exact (one_app _ _).symm


lemma cup (x : H J L V.coeff) (y : AbsH J V.coeff) :
    post p.cycle (V.cup x y) = W.cup (post p.cycle x) (post p.cycle y) := by
  induction x using H.induction with
  | add _ _ hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | roof R m f =>
    induction y using H.induction with
    | add _ _ hx hy => simp only [map_add,hx,hy]
    | roof S n g =>
      rw [cup_roof,post_roof,post_roof,post_roof,cup_roof]
      refine roof_congr (by omega) ?_
      intro X x
      induction x using TensorProduct.inductionOn with
      | tmul =>
        rw [Cycle.comp_app,LinearMap.comp_apply,pair_tmul,pair_tmul,Cycle.comp_app,
          Cycle.comp_app,LinearMap.comp_apply,LinearMap.comp_apply,cycle_apply,
          cycle_apply,cycle_apply,map_mul,zero_add]
      | add _ _ hx hy => rw [map_add,map_add,hx,hy]

end Hom

variable {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D} {F : D ⥤ C}

abbrev pull (F : D ⥤ C) (V : CDGA k C) : CDGA k D where
  obj X := V.obj (F.obj X)
  str _ := V.str _
  res u := V.res (F.map u)
  res_id _ _ := by rw [F.map_id,V.res_id]
  res_comp _ _ _ := by rw [F.map_comp,V.res_comp]

def Hom.pull (F : D ⥤ C) (p : V.Hom W) : (V.pull F).Hom (W.pull F) where
  app X := p.app (F.obj X)
  natural u := p.natural (F.map u)

variable (V) (h : Lifts F K J)

lemma pull_unit : H.pull h (V.unit J) = (V.pull F).unit K := by
  rw [unit,H.pull_roof]; rfl

lemma pull_cup (x : H J L V.coeff) (y : AbsH J V.coeff) :
    H.pull h (V.cup x y) = (V.pull F).cup (H.pull h x) (H.pull h y) := by
  induction x using H.induction with
  | add _ _ hx hy => rw [map_add,LinearMap.add_apply,map_add,map_add,map_add,
      LinearMap.add_apply,hx,hy]
  | roof R m f =>
    induction y using H.induction with
    | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | roof S n g =>
      rw [cup_roof,H.pull_roof,H.pull_roof,H.pull_roof,cup_roof]; rfl

lemma pre_cup [CharZero k] {M : Sys k C} (p : M.Hom L)
    (x : H J L V.coeff) (y : AbsH J V.coeff) :
    pre p (V.cup x y) = V.cup (pre p x) y := by
  induction x using H.induction with
  | add _ _ hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | roof R m f =>
    induction y using H.induction with
    | add _ _ hx hy => simp only [map_add,hx,hy]
    | roof S n g =>
      obtain ⟨R',a,ha⟩ := exists_over p R
      have ht : Over p (R'.tensor S) (R.tensor S)
          ((a.tensor (.id _)).cast (add_zero _)) := by
        intro X x
        induction x using TensorProduct.inductionOn with
        | tmul =>
          rw [Cycle.cast_app,Cycle.tensor_zero_tmul,Res.ε_tmul,Res.ε_tmul,
            ha,Cycle.id_app,LinearMap.id_apply,map_smul]
        | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
      rw [cup_roof, pre_roof ht, pre_roof ha, cup_roof,
        ← pair_pre V f g a (.id _)]
      rfl

end CDGA

namespace RingH

variable [CharZero k] {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D} {F : D ⥤ C}
  {U V W : CDGA k C}

def post (p : V.Hom W) : (signed J V).Hom (signed J W) where
  toAlgHom := AlgHom.ofLinearMap
    (ofH.toLinearMap ∘ₗ H.post p.cycle ∘ₗ ofH.symm.toLinearMap)
    (congrArg ofH p.unit) (fun _ _ => congrArg ofH (p.cup _ _))
  degree := H.degree_post (L := scalars k C) (J := J) p.cycle

lemma post_ofH (p : V.Hom W) (x : AbsH J V.coeff) :
    post p (ofH x) = ofH (H.post p.cycle x) := rfl

lemma post_roof (p : V.Hom W) (R : ScalarRes k J) {m} (f : Cycle R.toCoeff V.coeff m) :
    post p (roof R f) = roof R (p.cycle.comp f) :=
  congrArg ofH (H.post_roof p.cycle R f)

lemma post_id (x : RingH J V) : post (.id V) x = x :=
  congrArg ofH (H.post_id (ofH.symm x))

lemma post_post (p : V.Hom W) (q : U.Hom V) (x : RingH J U) :
    post p (post q x) = post (p.comp q) x :=
  congrArg ofH (H.post_post p.cycle q.cycle (ofH.symm x))

variable (h : Lifts F K J)

def pull : (signed J V).Hom (signed K (V.pull F)) where
  toAlgHom := AlgHom.ofLinearMap
    (ofH.toLinearMap ∘ₗ H.pull (L := scalars k C) (V := V.coeff) h ∘ₗ ofH.symm.toLinearMap)
    (congrArg ofH (V.pull_unit h)) (fun _ _ => congrArg ofH (V.pull_cup h _ _))
  degree := H.degree_pull (V := V.coeff) (L := scalars k C) h

lemma pull_ofH (x : AbsH J V.coeff) : pull h (ofH x) = ofH (H.pull h x) := rfl

lemma pull_post (p : V.Hom W) (x : RingH J V) :
    pull h (post p x) = post (p.pull F) (pull h x) :=
  congrArg ofH (H.pull_post h p.cycle (ofH.symm x))

lemma pull_id (x : RingH J V) : pull Lifts.id x = x :=
  congrArg ofH (H.pull_id (ofH.symm x))

lemma pull_pull {E : Type 1} [SmallCategory E] {I : GrothendieckTopology E}
    {G : E ⥤ D} (h' : Lifts G I K) (x : RingH J V) :
    pull h' (pull h x) = pull (h.comp h') x :=
  congrArg ofH (H.pull_pull h h' (ofH.symm x))

end RingH
end OAI.NumberTheory.Langlands.Hyper
