module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.Stage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Context.ContextShift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Presentation.PresentSheaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Membership
public import Mathlib.CategoryTheory.Sites.RegularEpi

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


/-!
# Stage objects and actions in the ambient topos

Definitionally the sheaves from `F.space`. Their slices are modeled as
stage sites by `Presentation.slice`. Free contexts give powers.
-/

noncomputable section

open Limits Context

variable {k Z : Type} [CommRing k] [Group Z]

namespace Frame

variable (F : Frame k Z) {c d c' : Context Z} {X Y : F.site.Test}

/-- Object at a stage. -/
abbrev object (sep : Bool) (c : Context Z) := (F.space sep c).sheaf

/-- Point as an element of object. -/
def objectPt (sep : Bool) (X : F.site.Test) (s : F.idx X ⟶ c) :
    SAt (F.object sep c).obj X :=
  (F.space sep c).η (.up s)

@[simp] theorem objectPt_res (sep : Bool) (f : X ⟶ Y) (s : F.idx Y ⟶ c) :
    rsec _ f (F.objectPt sep Y s) = F.objectPt sep X (F.subst f ≫ s) :=
  Presentation.rsec_η ..

/-- Substitution. -/
abbrev objectSub (sep : Bool) (u : c ⟶ d) :
    F.object sep c ⟶ F.object sep d :=
  (F.subHom sep u).map

/-- Quotient to separated object. -/
abbrev objectQuot (c : Context Z) :
    F.object false c ⟶ F.object true c :=
  (F.quotHom c).map

@[simp] theorem objectSub_pt (sep : Bool) (u : c ⟶ d) (s : F.idx X ⟶ c) :
    asec (F.objectSub sep u).hom X (F.objectPt sep X s) =
      F.objectPt sep X (s ≫ u) :=
  Presentation.Hom.map_η ..

@[simp] theorem objectQuot_pt (s : F.idx X ⟶ c) :
    asec (F.objectQuot c).hom X (F.objectPt false X s) = F.objectPt true X s :=
  Presentation.Hom.map_η ..

theorem objectSub_id (sep : Bool) (c : Context Z) :
    F.objectSub sep (𝟙 c) = 𝟙 _ := by
  rw [objectSub, subHom_id, Presentation.Hom.map_id]

theorem objectSub_comp (sep : Bool) (u : c ⟶ d) (v : d ⟶ c') :
    F.objectSub sep (u ≫ v) = F.objectSub sep u ≫ F.objectSub sep v := by
  rw [objectSub, subHom_comp, Presentation.Hom.map_comp]

theorem objectQuot_sub (u : c ⟶ d) :
    F.objectQuot c ≫ F.objectSub true u = F.objectSub false u ≫ F.objectQuot d := by
  unfold objectQuot objectSub
  rw [← Presentation.Hom.map_comp, ← Presentation.Hom.map_comp]

/-- Simultaneous shift action. -/
def objectShift (sep : Bool) (c : Context Z) : Z →* End (F.object sep c) where
  toFun z := F.objectSub sep (shift c z)
  map_one' := F.objectSub_id sep c
  map_mul' z w := F.objectSub_comp sep (shift c w) (shift c z)

/-- Action on the curve (or on Y). -/
abbrev objectAction (sep : Bool) := F.objectShift sep (free Z 1)

instance (c : Context Z) : Epi (F.objectQuot c) :=
  Presentation.Hom.Onto.epi
    (fun _ y => Locally.all (fun _ a => ⟨_, (F.space true c).matches_map a y⟩))

theorem objectQuot_effective (c : Context Z) : EffectiveEpi (F.objectQuot c) := by
  have := IsRegularEpiCategory.regularEpiOfEpi (F.objectQuot c)
  infer_instance

theorem object_ext {sep : Bool} {A : F.site.Sh} {f g : F.object sep c ⟶ A}
    (h : ∀ X s, asec f.hom X (F.objectPt sep X s) = asec g.hom X (F.objectPt sep X s)) :
    f = g :=
  Presentation.ext _ (fun _ _ => h _ _)

theorem locally_pt {sep : Bool} (x : SAt (F.object sep c).obj X) :
    Locally X (fun Y f => ∃ s, F.objectPt sep Y s = rsec _ f x) :=
  ((F.space sep c).locally_η x).mono (by rintro _ _ ⟨s,h⟩; exact ⟨s.down,h⟩)

theorem objectPt_eq [IsSite F.site] [F.TubeLaw] {s t : F.idx X ⟶ c} :
    F.objectPt true X s = F.objectPt true X t ↔ F.Agree true X s t := by
  refine ⟨fun h i => ?_, (F.space true c).η_eq⟩
  apply F.rel_of_contact
  refine bot_unique (Locally.ideal_le (((F.space true c).η_eq_iff.mp h).mono ?_))
  intro Y f hf
  rw [← F.contactIdeal_pull]
  have eq := F.rel_iff.mp (hf i)
  change F.contactIdeal Y ((F.subst f).pull (s.label i)) ((F.subst f).pull (t.label i)) = ⊥ at eq
  rw [eq]; exact bot_le

end Frame

namespace Presentation.Hom

variable {D : Display k} {P Q : Presentation D} (f : P.Hom Q)

def quotMap : P.quot ⟶ Q.quot :=
  mkAsec
    (fun X => Quotient.map (f.app X) fun _ _ h => f.congr h) (by
    intro Y X g y
    obtain ⟨y,rfl⟩ := Quotient.exists_rep y
    exact (Quotient.sound (f.naturality _ y)).symm)

theorem map_eq : f.map = (presheafToSheaf D.J _).map f.quotMap := by
  refine P.ext (fun X x => ?_)
  rw [map_η]
  exact congrArg (fun (g : P.quot ⟶ sheafify D.J Q.quot) => asec g X (Quotient.mk _ x)) (toSheafify_naturality D.J f.quotMap)

end Presentation.Hom

namespace Frame
variable (F : Frame k Z) (sep : Bool) (n : ℕ)


theorem coord_bijective (X : F.site.Test) :
    Function.Bijective
      (fun x i => asec (F.subHom sep (coord (free Z n) i).toOne).quotMap X x) := by
  constructor
  · intro x y h
    obtain ⟨⟨s⟩,rfl⟩ := Quotient.exists_rep x
    obtain ⟨⟨t⟩,rfl⟩ := Quotient.exists_rep y
    let p := fun i => (coord (free Z n) i).toOne
    have hh (i) : F.Agree sep X (s ≫ p i) (t ≫ p i) :=
      Quotient.exact (s := (F.space sep (free Z 1)).setoid X)
        (a := .up _) (b := .up _) (congrFun h i)
    apply Quotient.sound
    change F.Agree sep X s t
    cases sep with
    | false =>
      apply hom_ext
      intro i
      simpa [p] using congrArg (fun a => a.label 0) (F.agree_false.mp (hh i))
    | true =>
      intro i
      simpa [p] using hh i 0
  · intro x
    choose s h using fun i => Quotient.exists_rep (x i)
    let t := toFree (fun i : Fin n => (s i).down.label 0)
    refine ⟨Quotient.mk _ (.up t), funext (fun i => ?_)⟩
    change Quotient.mk _ (.up (t ≫ (coord _ i).toOne)) = x i
    have e : t ≫ (coord _ i).toOne = (s i).down := by
      apply hom_ext
      intro j
      have : j = 0 := Fin.eq_zero j
      subst j
      simp [t]
    rw [e]; exact h i

private def piLimit {I : Type} {A : Type 1} {B : I → Type 1} (p : ∀ i, A ⟶ B i)
    (h : Function.Bijective (fun a i => p i a)) : IsLimit (Fan.mk A p) :=
  Fan.IsLimit.mk _
    (fun s => ↾fun x => (h.2 (fun i => s.proj i x)).choose)
    (fun s i => by ext x; exact congrFun (h.2 (fun j => s.proj j x)).choose_spec i)
    (fun s m hm => by
      ext x
      apply h.1
      exact Eq.trans (funext (fun i => ConcreteCategory.congr_hom (hm i) x))
        (h.2 (fun j => s.proj j x)).choose_spec.symm)

/-- The free stages give powers. -/
@[no_expose] def objectPower : IsLimit (Fan.mk (F.object sep (free Z n))
    (fun i => F.objectSub sep (coord _ i).toOne)) := by
  simp only [objectSub, Presentation.Hom.map_eq]
  exact isLimitFanMkObjOfIsLimit _ _ _ (evaluationJointlyReflectsLimits _
    (fun X => (Fan.isLimitMapConeEquiv _ _ _).symm
      (piLimit _ (F.coord_bijective sep n X.unop))))

end Frame
end
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
