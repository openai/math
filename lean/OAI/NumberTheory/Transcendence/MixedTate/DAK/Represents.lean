module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Spaces
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Slice
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Rational

/-! Representable presheaves: Slice Yoneda vs qfree. -/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open Cell YTools

variable {C : Type*} [Category.{0} C] {X Y : C} {W W' : Space Cᵒᵖ}

structure Represents (X : C) (W : Space Cᵒᵖ) where
  generic : W.obj (op X)
  bij (Y : C) : Function.Bijective (fun f : Y ⟶ X => W.map f.op generic)

namespace Represents

variable (t : Represents X W) (r : Represents Y W') (s : ℤ)

def toQ : (Slice X s).yoneda ⟶ qfree W (-s) :=
  singleShiftDesc X (add_neg_cancel _) (qfree.gen _ _ t.generic)
    (Cx.single.cycle _)

lemma here_toQ : here (t.toQ s) () (-s) = qfree.gen W (-s) t.generic :=
  singleShiftDesc_gen ..

lemma natural (f : X ⟶ Y) (g : W ⟶ W') (e : g.app _ t.generic = W'.map f.op r.generic) :
    yonedaMap (Slice.map f s) ≫ r.toQ s = t.toQ s ≫ qfree.map g (-s) := by
  apply singleShift_hom_ext _ (add_neg_cancel s)
  rw [← here, ← here]
  rw [here_spot (Slice.spot f s),here_comp,here_toQ,here_toQ,
    qfree.gen_nat,qfree.map_gen]
  exact congrArg (qfree.gen _ _) e.symm

lemma coeff (z : ((Slice X s).yoneda.obj (op Y)).E (-s)) (f : Y ⟶ X) :
    Cx.single.val (((t.toQ s).app _).f _ z) (W.map f.op t.generic) =
      ((z.val ()).toFinsupp f : ℚ) := by
  classical
  rw [toQ,singleShiftDesc_app]
  generalize z.val () = x
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of g =>
    rw [ZArrow.act_of,qfree.gen_nat,qfree.gen,qcell.val_gen]
    simp [Finsupp.single_apply, (t.bij Y).1.eq_iff]
  | neg g ih => simpa using ih
  | add x y ih jh => simp [ih,jh]

lemma rational : RationalMono ((t.toQ s).app (op Y)) where
  mono i x y e := by
    by_cases h : i = -s
    · subst i
      ext ⟨⟩
      refine (FreeAbelianGroup.equivFinsupp _).injective (Finsupp.ext fun f => ?_)
      apply_fun ((↑) : ℤ → ℚ)
      · change ((x.val ()).toFinsupp f : ℚ) = ((y.val ()).toFinsupp f : ℚ)
        rw [← t.coeff _ x,← t.coeff _ y,e]
      · exact Int.cast_injective
    · ext j
      rw [x.supp j, y.supp j] <;> simp <;> omega
  clears i x := by
    by_cases h : i = -s
    · subst i
      induction x using qcell.induction with
      | zero => exact .zero _
      | add _ _ ih jh => exact ih.add jh
      | smul _ _ ih => exact ih.smul _
      | gen a =>
        obtain ⟨f,rfl⟩ := (t.bij Y).2 a
        change Clears _ (qfree.gen W (-s) (W.map f.op t.generic))
        rw [← qfree.gen_nat,← t.here_toQ,here, ← AddMonoidHom.comp_apply, ← Cx.comp_f,
          ← NatTrans.naturality,Cx.comp_f,AddMonoidHom.comp_apply]
        exact .map ..
    · rw [(Cx.single.subsingleton h).allEq x 0]; exact .zero _

lemma weq (F : Probe Cᵒᵖ) : F.Weq (t.toQ s) :=
  F.weq_of_rationalMono _ fun _ => t.rational s

end Represents

namespace Global

variable {k : Type} [Field k] {X Y : SmFT k} {W W' : Space CommRingCat.{0}}

abbrev Rep (X : SmFT k) (W : Space CommRingCat.{0}) := Represents X (gammaF k ⋙ W)

variable (t : Rep X W) (r : Rep Y W') (s : ℤ)

def send : (Slice X s).yoneda ⟶ globalize k (qfree W (-s)) := t.toQ s

lemma here_send : here (send t s) () (-s) = qfree.gen W (-s) t.generic :=
  t.here_toQ s

lemma natural (f : X ⟶ Y) (g : W ⟶ W')
    (e : g.app _ t.generic = W'.map ((gammaF k).map f.op) r.generic) :
    yonedaMap (Slice.map f s) ≫ send r s =
      send t s ≫ globalizeMap k (qfree.map g (-s)) :=
  t.natural r s f (Functor.whiskerLeft _ g) e

lemma weq (F : Probe (SmFT k)ᵒᵖ) : F.Weq (send t s) := t.weq s F

end Global
end OAI.NumberTheory.Transcendence.MixedTate.DAK
