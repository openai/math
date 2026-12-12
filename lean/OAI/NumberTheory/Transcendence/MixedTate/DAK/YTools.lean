module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.YonedaOps
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Tools for realizing Cells in presheaves

* `send`: functoriality in base category for maps from cells to presheaves,
  lifting along compatibility (`yonedaAlong`) with API on generators.
* Lifting through mono.
* Yoneda of terminal object.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK.YTools

open Cell

universe v
variable {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
variable {P P' : Cᵒᵖ ⥤ Cx.{v}} {Q : Dᵒᵖ ⥤ Cx.{v}} {R : Eᵒᵖ ⥤ Cx.{v}}
variable {A B : Cell C}

def here (f : A.yoneda ⟶ P) (i : A.ι) (n : ℤ) : (P.obj (op (A.X i))).E n :=
  (f.app _).f n (A.gen i n)

lemma here_ext {f g : A.yoneda ⟶ P} (h : ∀ i n, here f i n = here g i n) : f = g :=
  yoneda_hom_ext (fun i n _ => h i n)

lemma here_comp (f : A.yoneda ⟶ P) (g : P ⟶ P') (i n) :
    here (f ≫ g) i n = (g.app _).f n (here f i n) := rfl

section
variable (U : C ⥤ D) (V : D ⥤ E)

def res (f : (A.map U).yoneda ⟶ Q) : A.yoneda ⟶ U.op ⋙ Q :=
  A.yonedaAlong U ≫ Functor.whiskerLeft U.op f

def send (f : A.yoneda ⟶ U.op ⋙ Q) : (A.map U).yoneda ⟶ Q :=
  ((bijective_yonedaAlong U).surjective f).choose

lemma res_injective : Function.Injective (res (A := A) (Q := Q) U) :=
  (bijective_yonedaAlong U).injective

lemma res_send (f : A.yoneda ⟶ U.op ⋙ Q) : res U (send U f) = f :=
  ((bijective_yonedaAlong U).surjective f).choose_spec

lemma res_pre (f : A ⟶ B) (g : (B.map U).yoneda ⟶ Q) :
    res U (yonedaMap (mapMap U f) ≫ g) = yonedaMap f ≫ res U g := by
  rw [res, res, Functor.whiskerLeft_comp, yonedaAlong_naturality_assoc]

lemma send_pre (f : A ⟶ B) (g : B.yoneda ⟶ U.op ⋙ Q) :
    send U (yonedaMap f ≫ g) = yonedaMap (mapMap U f) ≫ send U g := by
  apply res_injective U
  rw [res_send, res_pre, res_send]

lemma here_res (f : (A.map U).yoneda ⟶ Q) (i : A.ι) (n) :
    here (res U f) i n = here f i n := by
  simp [here, res, yonedaAlong_gen]

lemma here_send (f : A.yoneda ⟶ U.op ⋙ Q) (i : A.ι) (n) :
    here (send U f) i n = here f i n := by
  exact (here_res U (send U f) i n).symm.trans
    (congrArg (here · i n) (res_send U f))

lemma here_throughMapCompIso (f : ((A.map U).map V).yoneda ⟶ R) (i : A.ι) (n) :
    here (yonedaMap (A.mapCompIso U V).hom ≫ f) i n = here f i n := by
  rw [here_comp, here, yonedaMap_gen]
  exact congrArg ((f.app _).f n) (ZArrow.act_delta _ ((A.map U).map V).X i n _)

lemma here_throughMapCompIsoInv (f : (A.map (U ⋙ V)).yoneda ⟶ R) (i : A.ι) (n) :
    here (yonedaMap (A.mapCompIso U V).inv ≫ f) i n = here f i n := by
  rw [here_comp, here, yonedaMap_gen]
  exact congrArg ((f.app _).f n) (ZArrow.act_delta _ (A.map (U ⋙ V)).X i n _)

end

lemma liftThrough (j : B.yoneda ⟶ P)
    (surj : ∀ i, Function.Surjective ((j.app (op (A.X i))).f (0 - A.deg i)))
    (inj : ∀ i, Function.Injective ((j.app (op (A.X i))).f (1 - A.deg i)))
    (f : A.yoneda ⟶ P) :
    ∃ g, yonedaMap g ≫ j = f := by
  have s : Function.Surjective ((A.cohTrans j).f 0) :=
    A.surj_cohNat (Cx.NatX.ofNatTrans j) surj
  have i : Function.Injective ((A.cohTrans j).f 1) :=
    A.inj_cohNat (Cx.NatX.ofNatTrans j) inj
  obtain ⟨x,h⟩ := s (yonedaCochain f)
  have hx : (A.coh B.yoneda).Cycle x := by
    rw [Cx.cycle_iff (show (0:ℤ)+1=1 from rfl)]
    apply i
    rw [map_zero, ← Cx.Hom.comm, h, (yonedaCycle _).d_zero]
  use yonedaPreimage (yonedaLift x hx)
  apply yonedaCochain_injective
  rw [yonedaMap_yonedaPreimage, yonedaCochain_comp, yonedaCochain_yonedaLift, h]

end OAI.NumberTheory.Transcendence.MixedTate.DAK.YTools

/-! ### Yoneda of a terminal object -/

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK.YTools

open Cell

variable {C : Type*} [Category.{0} C] {Z : C}
variable (t : Limits.IsTerminal Z)

abbrev constant (C : Type*) [Category.{0} C] : Cᵒᵖ ⥤ Cx :=
  (Functor.const _).obj (Cx.single 0 ℤ)

def pointCoeff (X : C) : (X ⟶ℤ Z) ≃+ ℤ :=
  @FreeAbelianGroup.uniqueEquiv _ { default := t.from _, uniq := fun _ => t.hom_ext .. }

lemma pointCoeff_comp {X Y : C} (f : X ⟶ Y) (v : Y ⟶ℤ Z) :
    pointCoeff t X (ZArrow.comp (FreeAbelianGroup.of f) v) = pointCoeff t Y v := by
  change FreeAbelianGroup.lift (fun _ => (1:ℤ)) _ = FreeAbelianGroup.lift (fun _ => (1:ℤ)) v
  induction v using FreeAbelianGroup.induction_on <;> simp [*]

def pointEquiv (s : Cᵒᵖ) (n : ℤ) :
    ((single Z).yoneda.obj s).E n ≃+ (Cx.single 0 ℤ).E n where
  toFun x := ⟨pointCoeff t _ (x.val ()), fun h => by rw [x.supp _ (by simpa), map_zero]⟩
  invFun x := ⟨fun _ => (pointCoeff t _).symm (Cx.single.val x), fun i h => by
    rw [Cx.single.val_zero_of_ne x (by simpa using h), map_zero]⟩
  left_inv _ := yoneda_ext fun _ => AddEquiv.symm_apply_apply ..
  right_inv _ := Cx.single.ext (AddEquiv.apply_symm_apply ..)
  map_add' x y := Cx.single.ext (map_add (pointCoeff t _) (x.val ()) (y.val ()))

def pointIso : (single Z).yoneda ≅ constant C :=
  yIsoOfEquiv (pointEquiv t)
    (fun s _ _ h x => by
      have e : ((single Z).yoneda.obj s).d h x = 0 :=
        yoneda_ext (by simp [yoneda_val_d])
      rw [e, map_zero]
      rfl)
    (fun f n x => Cx.single.ext (pointCoeff_comp t f.unop (x.val ())))

end OAI.NumberTheory.Transcendence.MixedTate.DAK.YTools
