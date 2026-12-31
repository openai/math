module

public import OAI.NumberTheory.Langlands.OfCategoryIndependent
public import OAI.NumberTheory.Langlands.TransformationBasic
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.OfCategoryBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Change of ambient abelian category with a comparison at wires. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u

variable {C D E : Ac.{u}} [Abel D] [Abel E]

namespace AI

/-- Relabel the PP system along a natural isomorphism. -/
@[instance_reducible]
def ppHom {F G : AF C D} (i : AI F G) : F.pp.Hom G.pp where
  app {X} := (i.app X).hom.push
  app_top {X} := ((i.app X).hom.push_top.trans (i.app X).hom_epic.range)
  app_bot {X} := (i.app X).hom.push_bot
  app_sup {X} := (i.app X).hom.push_sup
  app_inf {X} := (i.app X).hom_monic.push_inf
  app_map f p := by
    change (i.app _).hom.push ((F.map f).push p) = (G.map f).push _
    rw [← Mor.seq_push, i.natural, Mor.seq_push]
  app_pre f p := by
    change (i.app _).hom.push ((F.map f).pull p) = (G.map f).pull _
    rw [IsoA.push_eq_pull, IsoA.push_eq_pull, ← Mor.seq_pull, ← Mor.seq_pull, i.inv_natural]

variable {F : AF C D} {G : AF C E} {H : AF D E}

/-- Change of ambient via exact functor, matching on generators. -/
@[instance_reducible]
def across (i : AI (F.seq H) G) (h : H.Exact) :
    F.pp.Hom G.pp :=
  i.ppHom.comp (h.hom.pull F)

theorem across_apply (i : AI (F.seq H) G) (h : H.Exact) {X : C} (p : Sb (F X)) :
    i.across h p = (i.app X).hom.push (H.sub p) := rfl

theorem len_across [Measured E] (i : AI (F.seq H) G) (h : H.Exact)
    {X : C} (p : Sb (F X)) :
    (len E).sb (i.across h p) = len E (H p.obj) := by
  rw [across_apply, Length.sb_push_monic _ (i.app X).hom_monic]
  exact (len E).rk_monic (h.map_monic p.incl_monic)

end AI

namespace TI

variable [Tensor C] [Tensor D] [Tensor E]
  [Measured D] [Measured E] [TensorMeasured D] [TensorMeasured E]
  {F : TFun C D} {G : TFun C E} {H : TFun D E}

/-- Change of ambient respects rectangles. -/
theorem across_rect (i : TI (F.seq H) G) (h : H.Exact)
    {X Y : C} (p : Sb (F X)) (q : Sb (F Y)) :
    i.across h (F.wireSys.ten.rect p q) =
      G.wireSys.ten.rect (i.across h p) (i.across h q) := by
  have eq : (H.mul (F X) (F Y)).hom ≫ₐ H.map (F.mul X Y).hom ≫ₐ (i.app _).hom =
      (i.app X).hom ⊗ₐ (i.app Y).hom ≫ₐ (G.mul X Y).hom := by
    rw [← Mor.seq_assoc]
    exact i.mul X Y
  rw [F.wireSys_rect, G.wireSys_rect, AI.across_apply, AI.across_apply, AI.across_apply,
    h.sub_push, H.sub_tensor h.rightExact, ← Mor.seq_push, ← Mor.seq_push,
    eq, Mor.seq_push, Sb.push_tensor]

theorem across_compat (i : TI (F.seq H) G) (h : H.Exact) :
    F.wireSys.ten.Compat G.wireSys.ten (i.across h) := by
  intro Y X p
  rw [← TensorPP.rect_top, across_rect, RawPP.Hom.app_top, TensorPP.rect_top]

/-- Length-preserving change of ambient as a wire system embedding. -/
@[instance_reducible]
def wireEmb (i : TI (F.seq H) G) (h : H.Exact) (hl : ∀ X, len E (H X) = len D X) :
    F.wireSys.Emb G.wireSys where
  toHom := i.across h
  app_cyl := i.across_compat h
  rk_app p := (i.len_across h p).trans (hl _)

end TI
end OAI.NumberTheory.Langlands
