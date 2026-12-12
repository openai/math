module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.Connection
public import OAI.NumberTheory.Transcendence.Geo.Topos.SubcomplexDiagram
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Near

/-! # Finite products of coefficient systems -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

open CategoryTheory

variable {ι J : Type} [SmallCategory J] {S : Sites.{0} J}

namespace Pi

variable [Finite ι] (A : ι → Coeffs.{0,0} S)

@[implicit_reducible] def sh (j : J) : CxSh (S.obj j) where
  stalk z := Cx.pi fun i => ((A i).obj j).stalk z
  sheets n := Sheets.pi fun i => ((A i).obj j).sheets n
  additive n := inferInstanceAs (Sheets.pi fun i => ((A i).obj j).sheets n).Additive
  d_map e _ _ h i := ((A i).obj j).d_map e (h i)

def proj (i : ι) (j) : (sh A j).Hom ((A i).obj j) where
  app _ := Cx.pi.π _ i
  map _ _ _ h := h i
lemma arrow_ext {T : Site} {C : CxSh T} {j}
    (f g : C.Arrow (sh A j)) (b : f.base = g.base)
    (h : ∀ i, (proj A i j).arrow.comp f = (proj A i j).arrow.comp g) : f = g := by
  rcases f with ⟨F,f,f'⟩
  rcases g with ⟨G,g,g'⟩
  obtain rfl : F = G := b
  refine CxSh.Arrow.ext_apply rfl ?_
  intro z _ n x
  funext i
  exact DFunLike.congr_fun (congrArg (fun m => Cx.Hom.f m n)
    (eq_of_heq (CxSh.Arrow.app_heq_of_eq (h i) z))) x

def move {j k : J} (e : j ⟶ k) :
    ((S.map e).pullCx (sh A k)).Hom (sh A j) where
  app z := Cx.pi.map (fun i => (A i).atPt e z)
  map n _ _ h i :=
    ((A i).move e).map n ((S.map e).pull_map ((proj A i k).map n) h)

abbrev arrow {j k : J} (e : j ⟶ k) := CxSh.Arrow.ofHom _ (move A e)

lemma square {j k : J} (e : j ⟶ k) (i) :
    (proj A i j).arrow.comp (arrow A e) =
      ((A i).map e).comp (proj A i k).arrow :=
  CxSh.Arrow.ext_apply (by
    change (S.map e).comp (.id _) = (Geom.id _).comp (S.map e)
    simp) (fun _ _ _ _ => rfl)

@[implicit_reducible] def obj : Coeffs.{0,0} S where
  obj := sh A
  move := move A
  move_id j := arrow_ext A (arrow A _) _ (S.map_id j) fun i => by
    rw [square, Coeffs.map_id, CxSh.Arrow.id_comp,CxSh.Arrow.comp_id]
  move_comp e e' := arrow_ext A (arrow A _) ((arrow A e).comp (arrow A e'))
    (S.map_comp e e') fun i => by
      rw [square, ← CxSh.Arrow.comp_assoc, square, CxSh.Arrow.comp_assoc, square,
        Coeffs.map_comp, CxSh.Arrow.comp_assoc]

def π (i : ι) : (obj A).Hom (A i) where
  app := proj A i
  commute _ _ := Cx.Hom.ext (fun _ _ => rfl)

def lift {B : Coeffs.{0,0} S} (f : ∀ i, B.Hom (A i)) : B.Hom (obj A) where
  app j := {
    app := fun z => Cx.pi.lift (fun i => ((f i).app j).app z)
    map := fun n _ _ h i => ((f i).app j).map n h }
  commute e z := Cx.Hom.ext fun n x => funext fun i => (f i).commute_apply e z n x
def liftGr {B : Coeffs.{0,0} S} (f : ∀ i, Graded B (A i)) : Graded B (obj A) where
  f j z n := AddMonoidHom.pi (fun i => (f i).f j z n)
  map j n _ _ h i := (f i).map j n h
  commute e z n x := funext fun i => (f i).commute e z n x

end Pi

variable {A B C : Coeffs.{0,0} S}

abbrev point (f : A.Hom B) j z := (f.app j).app z
abbrev eval (f : A.Hom B) j z n := (point f j z).f n

@[implicit_reducible] def ker (f : A.Hom B) : A.Subcomplex where
  obj j := (f.app j).ker
  mapsTo {j k} e z n x h := by
    change eval f j z n ((A.atPt e z).f n x) = 0
    unfold eval point
    change (((f.app k).app (S.map e z)).f n x) = 0 at h
    rw [← f.commute_apply,h,map_zero]

def kerGr (f : A.Hom B) (g : Graded C A) (h : ∀ j z n x, eval f j z n (g.f j z n x) = 0) :
    Graded C (ker f).cx where
  f j z n :=
   { toFun := fun x => ⟨_,h j z n x⟩
     map_zero' := Subtype.ext (map_zero _)
     map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  map j n _ _ h := g.map j n h
  commute e z n x := Subtype.ext (g.commute e z n x)

def grade (f : A.Hom B) : Graded A B where
  f := eval f
  map j := (f.app j).map
  commute := f.commute_apply

def hom (g : Graded A B) (h : ∀ j z {n m} (e : n+1=m) x,
    ((B.obj j).stalk z).d e (g.f j z n x) = g.f j z m (((A.obj j).stalk z).d e x)) :
    A.Hom B where
  app j := ⟨fun z => ⟨_,h j z⟩,g.map j⟩
  commute e z := Cx.Hom.ext (g.commute e z)

end OAI.NumberTheory.Transcendence.IteratedPeriods.Katz
