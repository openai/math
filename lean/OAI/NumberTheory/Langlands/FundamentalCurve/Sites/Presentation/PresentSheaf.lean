module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Presentation.PresentationSite
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sheafify

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

noncomputable section

variable {k : Type} [CommRing k] {D : Display k}

namespace Presentation

/-- Label by sections. -/
@[implicit_reducible] def ofPsh (A : D.Psh) : Presentation D where
  val := SAt A
  map := rsec A
  map_id := rsec_id A
  map_comp := rsec_comp A
  rel _ := Eq
  equiv _ := ⟨fun _ => rfl,@Eq.symm _, @Eq.trans _⟩
  stable f := congrArg (rsec _ f)

variable (P : Presentation D) {X Y : D.Test}

def setoid (X) : Setoid (P.val X) := ⟨P.rel X, P.equiv X⟩

/-- Quotient presheaf. -/
def quot : D.Psh where
  obj X := Quotient (P.setoid X.unop)
  map f := ↾(Quotient.map (P.map f.unop) (fun _ _ => P.stable _))
  map_id X := by
    ext x
    refine Quotient.inductionOn x (fun x => ?_)
    change Quotient.mk _ (P.map (𝟙 _) x) = Quotient.mk _ x
    rw [P.map_id]
  map_comp f g := by
    ext x
    refine Quotient.inductionOn x (fun x => ?_)
    change Quotient.mk _ (P.map (g.unop ≫ f.unop) x) =
      Quotient.mk _ (P.map g.unop (P.map f.unop x))
    rw [P.map_comp]

/-- Presented sheaf. -/
def sheaf : D.Sh := (presheafToSheaf _ _).obj P.quot

/-- Image of a label. -/
def η (x : P.val X) : SAt P.sheaf.obj X := ηsec P.quot X (Quotient.mk _ x)

@[simp] theorem rsec_η (f : Y ⟶ X) (x : P.val X) :
    rsec _ f (P.η x) = P.η (P.map f x) :=
  rsec_ηsec ..

theorem η_eq {x x' : P.val X} (h : P.rel X x x') : P.η x = P.η x' :=
  congrArg (ηsec _ _) (Quotient.sound h)

theorem η_eq_iff {x x' : P.val X} :
    P.η x = P.η x' ↔ Locally X (fun _ f => P.rel _ (P.map f x) (P.map f x')) := by
  unfold η
  refine (ηsec_eq_iff (F := P.quot)).trans ?_
  have e {Y} (f : Y ⟶ X) : Quotient.mk (P.setoid Y) (P.map f x) = Quotient.mk _ (P.map f x') ↔
      P.rel _ (P.map f x) (P.map f x') := ⟨Quotient.exact, fun h => Quotient.sound h⟩
  exact ⟨fun h => h.mono (fun _ f => (e f).mp), fun h => h.mono (fun _ f => (e f).mpr)⟩

theorem locally_η (x : SAt P.sheaf.obj X) :
    Locally X (fun _ f => ∃ y, P.η y = rsec _ f x) := by
  refine (locally_ηsec (F := P.quot) x).mono ?_
  rintro Y f ⟨y,e⟩
  obtain ⟨z,rfl⟩ := Quotient.exists_rep y
  exact ⟨z,e⟩

theorem match_η {f : Y ⟶ X} {x : P.val X} {y : P.val Y} (h : P.Matches f y x) :
    P.η y = rsec _ f (P.η x) :=
  (P.η_eq h).trans (P.rsec_η ..).symm

def unit : P.Hom (ofPsh P.sheaf.obj) where
  app _ := P.η
  resp _ _ _ := P.match_η

variable {A : D.Sh}

theorem ext {t u : P.sheaf ⟶ A}
    (h : ∀ X (x : P.val X), asec t.hom X (P.η x) = asec u.hom X (P.η x)) : t = u := by
  ext1
  refine ext_ηsec (F := P.quot) A.property ?_
  intro X x
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  exact h X x

variable (l : ∀ X, P.val X → SAt A.obj X)
    (hl : ∀ ⦃X Y⦄ (f : X ⟶ Y) (x : P.val X) (y : P.val Y),
      P.Matches f x y → l X x = rsec A.obj f (l Y y))

def quotDesc : P.quot ⟶ A.obj :=
  mkAsec
    (fun X => Quotient.lift (l X) (fun x y h =>
      (hl (𝟙 X) x y ((P.matches_id ..).mpr h)).trans (rsec_id ..))) (by
    intro Y X f y
    obtain ⟨y,rfl⟩ := Quotient.exists_rep y
    exact (hl f _ _ (P.matches_map f y)).symm)

/-- Descend a matching family. -/
def desc : P.sheaf ⟶ A :=
  ⟨sheafifyLift _ (P.quotDesc l hl) A.property⟩

@[simp] theorem desc_η (x : P.val X) :
    asec (P.desc l hl).hom X (P.η x) = l X x :=
  sheafifyLift_ηsec (P.quotDesc l hl) A.property (Quotient.mk _ x)

/-- Universal property in section form. -/
def homEquiv (A : D.Sh) :
    (P.sheaf ⟶ A) ≃ (P.proj.functor.op ⋙ A.obj).sections where
  toFun t := mkGsec (fun X => asec t.hom _ (P.η (P.label X))) (by
    intro Y X f
    exact (rsec_asec _ (P.proj.map f) _).trans
      (congrArg _ (P.match_η (P.proj_matches f)).symm))
  invFun s := P.desc (fun X x => gsec s (P.test X x)) (by
    intro X Y f x y h
    let g : P.test X x ⟶ P.test Y y := P.arr _ h
    exact (rsec_gsec s g).symm)
  left_inv _ := P.ext (fun _ x => P.desc_η _ _ x)
  right_inv _ := ext_gsec (fun X => P.desc_η _ _ (P.label X))

theorem gsec_homEquiv (t : P.sheaf ⟶ A) (X : P.site.Test) :
    gsec (P.homEquiv A t) X = asec t.hom _ (P.η (P.label X)) := rfl

theorem homEquiv_symm_η (s : (P.proj.functor.op ⋙ A.obj).sections) (x : P.val X) :
    asec ((P.homEquiv A).symm s).hom X (P.η x) = gsec s (P.test X x) :=
  P.desc_η ..

namespace Hom

variable {P} {Q R : Presentation D} (f : P.Hom Q)

def map : P.sheaf ⟶ Q.sheaf :=
  P.desc (fun X x => Q.η (f.app X x))
    (fun _ _ a x y h => Q.match_η (f.resp a x y h))

@[simp] theorem map_η (x : P.val X) :
    asec f.map.hom X (P.η x) = Q.η (f.app X x) :=
  P.desc_η ..

theorem map_id (P : Presentation D) : (id P).map = 𝟙 _ :=
  P.ext (fun _ => map_η _)

theorem map_comp (g : Q.Hom R) : (f.comp g).map = f.map ≫ g.map := by
  apply P.ext
  intro X x
  change _ = asec (f.map.hom ≫ g.map.hom) _ _
  rw [asec_comp, map_η, map_η, map_η]

/-- Local surjectivity criterion on labels. -/
def Onto : Prop :=
  ∀ ⦃X⦄ (y : Q.val X), Locally X (fun Y a => ∃ x, Q.Matches a (f.app Y x) y)

/-- Local reflection. -/
def Detects : Prop :=
  ∀ ⦃X⦄ (x y : P.val X), Q.rel X (f.app X x) (f.app X y) →
    Locally X (fun _ a => P.rel _ (P.map a x) (P.map a y))

variable {f}

theorem Onto.epi (h : f.Onto) : Epi f.map := by
  rw [sheaf_epi_iff]
  intro X y
  refine (Q.locally_η y).bind ?_
  rintro Y a ⟨z,e⟩
  refine (h z).mono ?_
  rintro Z b ⟨x,hx⟩
  exact ⟨P.η x, by rw [map_η, Q.match_η hx, e, rsec_comp]⟩

theorem Detects.reflect (h : f.Detects) {x y : P.val X}
    (e : Q.η (f.app X x) = Q.η (f.app X y)) : P.η x = P.η y := by
  rw [Q.η_eq_iff] at e
  rw [P.η_eq_iff]
  refine e.bind ?_
  intro Y a e'
  have he := (Q.equiv Y).trans (f.naturality a x)
    ((Q.equiv Y).trans e' ((Q.equiv Y).symm (f.naturality a y)))
  exact (h _ _ he).mono (fun _ _ w => by rwa [P.map_comp, P.map_comp])

theorem Detects.injective (h : f.Detects) (X) :
    Function.Injective (asec f.map.hom X) := by
  intro x y e
  refine Locally.eq P.sheaf.property
    (((P.locally_η x).and (P.locally_η y)).mono ?_)
  rintro Y a ⟨⟨x',ex⟩,y',ey⟩
  rw [← ex, ← ey]
  apply h.reflect
  rw [← f.map_η, ← f.map_η, ex, ey, ← rsec_asec, ← rsec_asec, e]

theorem Detects.mono (h : f.Detects) : Mono f.map where
  right_cancellation := by
    intro Z t u e
    ext1
    apply ext_asec
    intro X x
    exact h.injective X (congrArg (fun i => asec i.hom X x) e)

theorem isIso_map (h : f.Onto) (h' : f.Detects) : IsIso f.map := by
  have := h.epi
  have := h'.mono
  exact isIso_of_mono_of_epi _

end Hom

theorem unit_onto : P.unit.Onto :=
  fun _ y => P.locally_η y

theorem unit_detects : P.unit.Detects :=
  fun _ _ _ e => P.η_eq_iff.mp e

end Presentation
end
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
