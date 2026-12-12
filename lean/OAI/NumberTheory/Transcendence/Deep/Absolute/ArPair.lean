module

public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
public import OAI.NumberTheory.Transcendence.Geo.Cx.Actions
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Arithmetic pairs

We use a generous variant of the arithmetic pair h-site:
* pairs X → Y, Y proper over B, X separated finite type over k;
* coverings tested on lifts of valuation rings W (in algebraically
  closed fields) over k, probing X.

These definitions are for recognition of the absolute p-adic comparison
in terms of Beilinson's h method. We also spell out the meaning of a
skyscraper resolution of a complex of presheaves on arithmetic pairs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep
open CategoryTheory Limits AlgebraicGeometry Opposite

variable {B k : Type} [CommRing B] [Field k]

/-- An enlarged arithmetic pair. -/
structure ArPair (ι : B →+* k) where
  X : SchFT k
  Y : SchFT B
  [proper : IsProper Y.π]
  j : X.X ⟶ Y.X
  comm : j ≫ Y.π = X.π ≫ Sp.map ι

attribute [instance] ArPair.proper
attribute [reassoc] ArPair.comm

variable {ι : B →+* k}

namespace ArPair

variable {P Q R : ArPair ι}

structure Hom (P Q : ArPair ι) where
  left : P.X ⟶ Q.X
  right : P.Y ⟶ Q.Y
  comm : left.hom ≫ Q.j = P.j ≫ right.hom

attribute [reassoc] Hom.comm

lemma hom_ext {f g : Hom P Q} (h₁ : f.left = g.left) (h₂ : f.right = g.right) : f = g := by
  cases f; cases g; cases h₁; cases h₂; rfl

instance : Category (ArPair ι) where
  Hom := Hom
  id P := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.left ≫ g.left, f.right ≫ g.right, by
    rw [SFT.comp_hom, Category.assoc, g.comm, f.comm_assoc, SFT.comp_hom]⟩
  id_comp _ := hom_ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := hom_ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := hom_ext (Category.assoc ..) (Category.assoc ..)

@[ext]
lemma ext {f g : P ⟶ Q} (h₁ : f.left = g.left) (h₂ : f.right = g.right) : f = g :=
  hom_ext h₁ h₂

@[simp] lemma id_left (P : ArPair ι) : (𝟙 P : P ⟶ P).left = 𝟙 _ := rfl
@[simp] lemma id_right (P : ArPair ι) : (𝟙 P : P ⟶ P).right = 𝟙 _ := rfl
@[simp] lemma comp_left (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).left = f.left ≫ g.left := rfl
@[simp] lemma comp_right (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).right = f.right ≫ g.right := rfl

@[simps] def left (ι : B →+* k) : ArPair ι ⥤ SchFT k where
  obj P := P.X
  map f := f.left

@[simps] def right (ι : B →+* k) : ArPair ι ⥤ SchFT B where
  obj P := P.Y
  map f := f.right

def trivial (ι : B →+* k) (X : SchFT k) : ArPair ι where
  X := X
  Y := SFT.base (Sp B)
  j := X.π ≫ Sp.map ι
  comm := Category.comp_id _

def mapTrivial {X : SchFT k} (P : ArPair ι) (f : P.X ⟶ X) : P ⟶ trivial ι X :=
  ⟨f, P.Y.toBase, (f.over_assoc (Sp.map ι)).trans P.comm.symm⟩

def base (ι : B →+* k) : ArPair ι := trivial ι (SFT.base (Sp k))
def toBase (P : ArPair ι) : P ⟶ base ι := mapTrivial P P.X.toBase

def isTerminal (ι : B →+* k) : IsTerminal (base ι) :=
  .ofUniqueHom toBase fun _ _ => ext (SFT.hom_base _) (SFT.hom_base _)

lemma proper_right (f : P ⟶ Q) : IsProper f.right.hom :=
  have : IsProper (f.right.hom ≫ Q.Y.π) := by rw [f.right.over]; infer_instance
  IsProper.of_comp _ Q.Y.π

lemma isPullback {S : ArPair ι} {a : S ⟶ P} {b : S ⟶ Q} {f : P ⟶ R} {g : Q ⟶ R}
    (h : IsPullback a.left b.left f.left g.left)
    (h' : IsPullback a.right b.right f.right g.right) : IsPullback a b f g := by
  refine .mk' (ext h.w h'.w) ?_ ?_
  · intro T x y e e'
    exact ext (h.hom_ext (congrArg Hom.left e) (congrArg Hom.left e'))
      (h'.hom_ext (congrArg Hom.right e) (congrArg Hom.right e'))
  · intro T x y e
    refine ⟨⟨h.lift x.left y.left (congrArg Hom.left e),
      h'.lift x.right y.right (congrArg Hom.right e), ?_⟩,
      ext (h.lift_fst ..) (h'.lift_fst ..), ext (h.lift_snd ..) (h'.lift_snd ..)⟩
    apply (SFT.isPullback_hom h').hom_ext
    · rw [Category.assoc, Category.assoc, ← a.comm, ← Category.assoc,
        ← SFT.comp_hom, ← SFT.comp_hom, h.lift_fst, h'.lift_fst, x.comm]
    · rw [Category.assoc, Category.assoc, ← b.comm, ← Category.assoc,
        ← SFT.comp_hom, ← SFT.comp_hom, h.lift_snd, h'.lift_snd, y.comm]

lemma exists_pb (f : P ⟶ R) (g : Q ⟶ R) :
    ∃ (S : ArPair ι) (a : S ⟶ P) (b : S ⟶ Q),
      IsPullback a.left b.left f.left g.left ∧
      IsPullback a.right b.right f.right g.right := by
  let A := pullback f.left g.left
  let Z := pullback f.right g.right
  let a : A ⟶ _ := pullback.fst _ _
  let b : A ⟶ _ := pullback.snd _ _
  let a' : Z ⟶ _ := pullback.fst _ _
  let b' : Z ⟶ _ := pullback.snd _ _
  have h : IsPullback a b f.left g.left := .of_hasPullback ..
  have h' : IsPullback a' b' f.right g.right := .of_hasPullback ..
  have t := SFT.isPullback_hom h'
  have : IsProper a'.hom :=
    MorphismProperty.of_isPullback (P := @IsProper) t.flip (proper_right g)
  have : IsProper Z.π := by rw [← a'.over]; infer_instance
  have w : (a.hom ≫ P.j) ≫ f.right.hom = (b.hom ≫ Q.j) ≫ g.right.hom := by
    rw [Category.assoc, Category.assoc, ← f.comm, ← g.comm, (SFT.isPullback_hom h).w_assoc]
  have u : t.lift _ _ w ≫ Z.π = A.π ≫ Sp.map ι := by
    rw [← a'.over, t.lift_fst_assoc, Category.assoc, P.comm, a.over_assoc]
  exact ⟨⟨A, Z, t.lift _ _ w, u⟩,
    ⟨a, a', (t.lift_fst _ _ _).symm⟩, ⟨b, b', (t.lift_snd _ _ _).symm⟩, h, h'⟩

end ArPair

/-- h points. We use valuation rings in algebraically closed fields. -/
structure ArPt (k : Type) [Field k] where
  Ω : Type
  [field : Field Ω]
  [isAlgClosed : IsAlgClosed Ω]
  W : ValuationSubring Ω
  emb : k →+* W

attribute [instance] ArPt.field ArPt.isAlgClosed

abbrev ArPt.on (w : ArPt k) (X : SchFT k) := X.pt (Sp.pt w.emb)

namespace ArPair

variable {P Q R : ArPair ι} {w : ArPt k}

def basePt (w : ArPt k) : w.on (SFT.base (Sp k)) := ⟨_, Scheme.pt.pt_id _⟩

lemma basePt_eq (x : w.on (SFT.base (Sp k))) : x = basePt w :=
  Subtype.ext <| (Scheme.pt.pt_id _).symm.trans x.prop

lemma nhds_joint (f : P ⟶ R) (g : Q ⟶ R) (x : w.on P.X) (y : w.on Q.X)
    (e : f.left.pt x = g.left.pt y) :
    ∃ (S : ArPair ι) (a : S ⟶ P) (b : S ⟶ Q) (z : w.on S.X),
      a ≫ f = b ≫ g ∧ a.left.pt z = x ∧ b.left.pt z = y := by
  obtain ⟨S, a, b, h, h'⟩ := exists_pb f g
  have t := SFT.isPullback_hom h
  let z := t.lift x.1.hom y.1.hom (congrArg (fun z => z.val.hom) e)
  have : S.X.π.pt ⟨z⟩ = Sp.pt w.emb := by
    rw [← x.prop, ← a.left.over]
    exact Scheme.pt.ext (t.lift_fst_assoc ..)
  exact ⟨S, a, b, ⟨_, this⟩, (isPullback h h').w,
    Subtype.ext <| Scheme.pt.ext <| t.lift_fst ..,
    Subtype.ext <| Scheme.pt.ext <| t.lift_snd ..⟩

lemma nhds_pair (x : w.on P.X) (y : w.on Q.X) :
    ∃ (S : ArPair ι) (a : S ⟶ P) (b : S ⟶ Q) (z : w.on S.X),
      a.left.pt z = x ∧ b.left.pt z = y := by
  obtain ⟨S, a, b, z, _, h⟩ := nhds_joint P.toBase Q.toBase x y
    ((basePt_eq _).trans (basePt_eq _).symm)
  exact ⟨S, a, b, z, h⟩

lemma nhds_equal (f g : P ⟶ Q) (x : w.on P.X) (e : f.left.pt x = g.left.pt x) :
    ∃ (R : ArPair ι) (c : R ⟶ P) (z : w.on R.X),
      c ≫ f = c ≫ g ∧ c.left.pt z = x := by
  obtain ⟨S, a, b, h, h'⟩ := exists_pb Q.toBase Q.toBase
  have t := isPullback h h'
  let u := t.lift f g ((isTerminal ι).hom_ext _ _)
  let v := t.lift (𝟙 Q) (𝟙 Q) rfl
  have h₁ : a.left.pt (u.left.pt x) = a.left.pt (v.left.pt (f.left.pt x)) := by
    rw [← SFT.pt_comp, ← SFT.pt_comp, ← comp_left, ← comp_left,
      t.lift_fst, t.lift_fst, id_left, SFT.pt_id]
  have h₂ : b.left.pt (u.left.pt x) = b.left.pt (v.left.pt (f.left.pt x)) := by
    rw [← SFT.pt_comp, ← SFT.pt_comp, ← comp_left, ← comp_left,
      t.lift_snd, t.lift_snd, id_left, SFT.pt_id, e]
  obtain ⟨R, c, d, z, comm, hc, _⟩ := nhds_joint u v x (f.left.pt x)
    (Subtype.ext <| Scheme.pt.ext <| (SFT.isPullback_hom h).hom_ext
      (congrArg (fun x => x.val.hom) h₁) (congrArg (fun x => x.val.hom) h₂))
  have hca := congrArg (· ≫ a) comm
  have hcb := congrArg (· ≫ b) comm
  simp only [u, v, Category.assoc, t.lift_fst, t.lift_snd] at hca hcb
  exact ⟨R, c, z, hca.trans hcb.symm, hc⟩

/-- Quasi-isomorphism on h-stalks. We write out injectivity and surjectivity
on filtered colimits of cohomology as the usual existence of local witnesses. -/
structure LocQiso {C : (ArPair ι)ᵒᵖ ⥤ Cx} {D : (ArPair ι)ᵒᵖ ⥤ Cx}
    (u : Cx.NatX C D) : Prop where
  inj (w : ArPt k) (P : ArPair ι) (x : w.on P.X) (i : ℤ)
    (a : (C.obj (op P)).H i) (h : (u.app (op P)).H i a = 0) :
    ∃ (Q : ArPair ι) (f : Q ⟶ P) (y : w.on Q.X),
      f.left.pt y = x ∧ (C.map f.op).H i a = 0
  surj (w : ArPt k) (P : ArPair ι) (x : w.on P.X) (i : ℤ)
    (a : (D.obj (op P)).H i) :
    ∃ (Q : ArPair ι) (f : Q ⟶ P) (y : w.on Q.X),
      f.left.pt y = x ∧ ∃ b, (u.app (op Q)).H i b = (D.map f.op).H i a

/-- Termwise products of h-skyscrapers. -/
def Skyscraper (A : (SchFT k)ᵒᵖ ⥤ Cx) : Prop :=
  ∀ i : ℤ, ∃ (I : Type 1) (w : I → ArPt k) (G : I → AddCommGrpCat.{1})
      (e : ∀ X, (A.obj (op X)).E i ≃+ ∀ j, (w j).on X → G j),
    ∀ ⦃X Y⦄ (f : X ⟶ Y) (t : _) j x, e X ((A.map f.op).f i t) j x = e Y t j (f.pt x)

/-- An explicit derived h-sheafification: skyscraper resolution.

The object refined is a cochain complex presheaf `C` on enlarged pairs.
The output `A` lives on X alone and the natural transformation is on pairs.
-/
structure HResolution {C : (ArPair ι)ᵒᵖ ⥤ Cx} (A : (SchFT k)ᵒᵖ ⥤ Cx)
    (u : Cx.NatX C ((left ι).op ⋙ A)) : Prop where
  loc : LocQiso u
  skyscraper : Skyscraper A
  ge (X) : (A.obj X).IsGE 0

end ArPair

end OAI.NumberTheory.Transcendence.Deep
