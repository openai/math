module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Suspension
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.YTools

/-! Evaluation on the generator of a shifted representable. -/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open Cell Raw

variable {C D : Type*} [Category.{0} C] [Category.{0} D]
variable {P P' : Cᵒᵖ ⥤ Cx.{0}} {Q : Dᵒᵖ ⥤ Cx.{0}}
variable {A B : Cell C} {s n : ℤ}

namespace YTools

lemma here_spot {f : A ⟶ B} {i : A.ι} {j : B.ι} {g : A.X i ⟶ B.X j}
    (h : f.Spot i j (FreeAbelianGroup.of g)) (p : B.yoneda ⟶ P) (n) :
    here (yonedaMap f ≫ p) i n = (P.map g.op).f n (here p j n) := by
  rw [here_comp, here, yonedaMap_gen, Fintype.sum_eq_single j]
  · rw [h.toRow.1, ZArrow.act_of, ← AddMonoidHom.comp_apply,← Cx.comp_f,
      p.naturality,Cx.comp_f]; rfl
  intro k hk
  simp [h.toRow.off _ hk]

def shifted (f : A.yoneda ⟶ P) (s : ℤ) :
    (A.shift s).yoneda ⟶ Cx.shiftF P s :=
  (A.yonedaShiftIso s).hom ≫ Cx.shiftF.map f s

lemma here_shifted (f : A.yoneda ⟶ P) (i : A.ι) {m} (e : n+s=m) (h : A.deg i + m = 0) :
    here (shifted f s) i n = Cx.shift.mk e (here f i m) := by
  subst m
  have w : A.yShiftEquiv s _ n ((A.shift s).gen i n) = A.gen i (n+s) := by
    ext j
    rw [val_yShiftEquiv,val_gen i h,val_gen i (A := A.shift s) (by simp; omega)]
    rfl
  exact congrArg ((f.app _).f _) w

end YTools
open YTools

namespace Slice

variable {X Y : C}

def sign (n : ℤ) (M : Type*) [AddCommGroup M] : M ≃+ M where
  toFun := (ySign n • ·)
  invFun := (ySign n • ·)
  left_inv := ySign_twice n
  right_inv := ySign_twice n
  map_add' := smul_add _

def run (e : s+n=0) : Raw (Slice X s) P ≃+ (P.obj (op X)).H n :=
  (singleShiftH P X e).trans (sign n _)

lemma run_cl (e : s+n=0) (f : (Slice X s).yoneda ⟶ P) :
    run e (yonedaCl f) = (P.obj (op X)).cl (here f () n) := by
  rw [run,AddEquiv.trans_apply, singleShiftH_yonedaCl]
  exact ySign_twice _ _

lemma run_map (e : s+n=0) (p : X ⟶ Y) (x : Raw (Slice Y s) P) :
    run e (pre (Slice.map p s) x) = (P.map p.op).H n (run e x) := by
  rw [run,Raw.pre,Slice.map, AddEquiv.trans_apply,singleShiftH_naturality]
  exact (map_zsmul _ _ _).symm

lemma run_post (e : s+n=0) (p : P ⟶ P') (x : Raw (Slice X s) P) :
    run e (post p x) = (p.app _).H n (run e x) := by
  rw [run,post,AddEquiv.trans_apply, singleShiftH_trans]
  exact (map_zsmul _ _ _).symm

lemma run_restrict (e : s+n=0) (F : C ⥤ D) {Y : D}
    {f : (Slice X s).map F ⟶ Slice Y s} {g : F.obj X ⟶ Y}
    (h : f.Spot () () (FreeAbelianGroup.of g)) (x : Raw (Slice Y s) Q) :
    run e (restrict F (pre f x)) = (Q.map g.op).H n (run e x) := by
  obtain ⟨p,rfl⟩ := yonedaCl_surjective x
  rw [pre_cl, restrict_cl, run_cl, run_cl, ← res, here_res, here_spot h]
  exact ((Q.map g.op).H_cl (cycle_app_gen ..)).symm

end Slice
end OAI.NumberTheory.Transcendence.MixedTate.DAK
