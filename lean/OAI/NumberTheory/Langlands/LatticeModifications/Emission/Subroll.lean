module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Beacon
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Yokes on subrolls

Think of reading some filtered part of the raw packet values.
If the subobjects being used match under the given yoke on the
ambient rolls, the yoke passes to the restricted rolls.
In particular denominators still act invertibly: they are injective,
hence bijective by finite length.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open _root_.CategoryTheory DG
open scoped Ac

variable {G H : Graph} {T : Type} [SmallCategory T]
variable {A B : Ac} [Abel A] [Abel B]

/-- Roll using subobjects at live positions. -/
structure Subroll (X R : Roll G T A) where
  live {x t} : X.live x t → R.live x t
  ι {x t} : X.live x t → (X.obj x t ⟶ R.obj x t)
  monic {x t} (a : X.live x t) : (Mor.ofCat (ι a)).Monic
  map (x) {t u} (f : t ⟶ u) (a b) :
    X.map x f ≫ ι b = ι a ≫ R.map x f
  stroke {x y} (e : G.edge x y) (t a b) :
    X.stroke e t ≫ ι b = ι a ≫ R.stroke e t

attribute [reassoc] Subroll.map Subroll.stroke

namespace Subroll
variable {X R : Roll G T A} (i : Subroll X R)

def range {x t} (a : X.live x t) := (Mor.ofCat (i.ι a)).range

instance {x t} (a : X.live x t) : Mono (i.ι a) :=
  ⟨fun _ _ h => (i.monic a).cancel.mp h⟩

@[instance_reducible]
def pre (f : Graph.Map H G) : Subroll (X.pre f) (R.pre f) where
  live := i.live
  ι := i.ι
  monic := i.monic
  map x := i.map (f.obj x)
  stroke e := i.stroke (f.map e)

@[instance_reducible]
def post (F : AF A B) (h : F.Exact) :
    Subroll (X.post (showAF F)) (R.post (showAF F)) where
  live := i.live
  ι a := (showAF F).map (i.ι a)
  monic a := h.map_monic (i.monic a)
  map x _ _ f a b := by
    simpa only [Functor.map_comp] using! congrArg (showAF F).map (i.map x f a b)
  stroke e t a b := by
    simpa only [Functor.map_comp] using! congrArg (showAF F).map (i.stroke e t a b)

theorem range_post (F : AF A B) (h : F.Exact) {x t} (a : X.live x t) :
    (i.post F h).range (x := x) (t := t) a = F.sub (i.range a) :=
  (h.sub_range (Mor.ofCat (i.ι a))).symm

end Subroll

namespace Signal.Yoke
variable {S : Signal G H} {R X : Roll G T A} {R' Y : Roll H T A}
variable (w : S.Yoke R R') (i : Subroll X R) (j : Subroll Y R')

def Align : Prop :=
  ∀ (x t) (a : X.live x t) (b : Y.live (S.v x) t),
    (Mor.ofCat (w.iso x t (i.live a) (j.live b)).hom).push (i.range a) =
      j.range b

theorem range_ident {P Q Z : A} {f : Mor P Z} {g : Mor Q Z}
    (hf : f.Monic) (hg : g.Monic) (h : f.range = g.range) :
    ∃ e : IsoA P Q, e.hom ≫ₐ g = f := by
  obtain ⟨a,ha⟩ := hg.exists_lift f h.le
  obtain ⟨b,hb⟩ := hf.exists_lift g h.ge
  exact ⟨⟨a,b, hf.cancel.mp (by rw [Mor.seq_assoc,hb,ha,Mor.aid_seq]),
    hg.cancel.mp (by rw [Mor.seq_assoc,ha,hb,Mor.aid_seq])⟩,ha⟩

private theorem monic_iso {P Q : A} (e : P ≅ Q) : (Mor.ofCat e.hom).Monic :=
  (show IsoA P Q from ⟨e.hom,e.inv,e.hom_inv_id,e.inv_hom_id⟩).hom_monic

theorem lifts (h : w.Align i j) (x t)
    (a : X.live x t) (b : Y.live (S.v x) t) :
    ∃ e : X.obj x t ≅ Y.obj (S.v x) t, e.hom ≫ j.ι b =
      i.ι a ≫ (w.iso x t (i.live a) (j.live b)).hom := by
  obtain ⟨e,he⟩ := range_ident
    ((i.monic a).seq (monic_iso (w.iso x t (i.live a) (j.live b))))
    (j.monic b) ((Mor.range_seq ..).trans (h x t a b))
  exact ⟨showIso e,he⟩

variable (h : w.Align i j)

def restrictIso (x t) (a : X.live x t) (b : Y.live (S.v x) t) :=
  (w.lifts i j h x t a b).choose

@[reassoc]
theorem restrictIso_hom (x t a b) :
    (w.restrictIso i j h x t a b).hom ≫ j.ι b =
      i.ι a ≫ (w.iso x t (i.live a) (j.live b)).hom :=
  (w.lifts i j h x t a b).choose_spec

@[reassoc]
theorem restrictIso_inv (x t a b) :
    (w.restrictIso i j h x t a b).inv ≫ i.ι a =
      j.ι b ≫ (w.iso x t (i.live a) (j.live b)).inv := by
  rw [← cancel_epi (w.restrictIso i j h x t a b).hom, Iso.hom_inv_id_assoc,
    restrictIso_hom_assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc]
theorem restrict_pin (S : Signal G H) (j : Subroll Y R')
    {x y} (e : G.edge x y) (p : S.paths e) (t) (b : Y.live (S.v x) t) :
    S.pin Y e p t ≫ j.ι b = j.ι b ≫ S.pin R' e p t := by
  unfold pin
  cases S.den e p with
  | none => simp
  | some d => exact j.stroke d t b b

variable [Measured A]

private theorem iso_endo {P : A} (f : P ⟶ P) (hf : (Mor.ofCat f).Monic) : IsIso f :=
  isIso_cat ((len_faithful A).isIso_iff.mpr
    ⟨(len A).rk_monic hf,(len A).rk_monic hf⟩)

/-- Yoke restricted to matched subrolls. -/
def restrict : S.Yoke X Y where
  iso := w.restrictIso i j h
  natural x _ _ f a b c d := by
    rw [← cancel_mono (j.ι d), Category.assoc, restrictIso_hom,
      i.map_assoc x f a c, w.natural x f (i.live a) (j.live b),
      Category.assoc, j.map _ f b d, restrictIso_hom_assoc]
  isIso {x y} e p t a b c d := by
    have := w.isIso e p t (i.live a) (j.live b) (i.live c) (j.live d)
    apply iso_endo
    apply Mor.Monic.of_seq (g := Mor.ofCat (j.ι b))
    change (Mor.ofCat (S.pin Y e p t ≫ j.ι b)).Monic
    rw [restrict_pin]
    exact (j.monic b).seq (monic_iso (asIso (S.pin R' e p t)))
  commute e p t a b c d := by
    rw [← cancel_mono (j.ι d)]
    simp only [Category.assoc]
    rw [restrictIso_hom, i.stroke_assoc e t a c, restrictIso_inv_assoc,
      restrict_pin_assoc, w.commute, j.stroke _ t b d]

end Signal.Yoke
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
