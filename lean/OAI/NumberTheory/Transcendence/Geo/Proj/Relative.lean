module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda

/-! # Relative projective space

The SFT version of projective space over a base. In particular, a relative
point above `s` is the same as a point in absolute projective space; morphisms
lift similarly.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.PSpace

variable {ι : Type} [Finite ι] {S T U : Scheme.{0}}

section
variable (ι) (S)

/-- Relative projective space. -/
def rel (ι : Type) [Finite ι] (S : Scheme.{0}) : SFT S where
  X := S ⨯ PSpace ι
  π := prod.fst
  sft := {}

def relSnd (ι : Type) [Finite ι] (S : Scheme.{0}) : (rel ι S).X ⟶ PSpace ι := prod.snd

instance : IsProper (rel ι S).π := by unfold rel; exact inferInstanceAs (IsProper prod.fst)

instance : IsProjective (rel ι S).π where
  embedding := by
    refine ⟨ι, inferInstance, relSnd ι S, ?_⟩
    change IsClosedImmersion (prod.lift prod.fst prod.snd : S ⨯ PSpace ι ⟶ _)
    simp
    infer_instance

lemma rel_pb : IsPullback (rel ι S).π (relSnd ι S) (terminal.from _) (terminal.from _) :=
  .of_hasBinaryProduct' _ _

end


variable {X Y : SFT S}

lemma rel_ext {f g : X ⟶ rel ι S} (h : f.hom ≫ relSnd ι S = g.hom ≫ relSnd ι S) : f = g :=
  SFT.Hom.ext <| (rel_pb ι S).hom_ext (by rw [f.over,g.over]) h

def relLift (X : SFT S) (f : X.X ⟶ PSpace ι) : X ⟶ rel ι S :=
  ⟨prod.lift X.π f, prod.lift_fst ..⟩

@[reassoc (attr := simp)]
lemma relLift_snd (X : SFT S) (f : X.X ⟶ PSpace ι) :
    (relLift X f).hom ≫ relSnd ι S = f :=
  prod.lift_snd ..

@[simp]
lemma relLift_eta (f : X ⟶ rel ι S) : relLift X (f.hom ≫ relSnd ι S) = f :=
  rel_ext (relLift_snd ..)

lemma comp_relLift (u : X ⟶ Y) (f : Y.X ⟶ PSpace ι) :
    u ≫ relLift Y f = relLift X (u.hom ≫ f) :=
  rel_ext (by simp)

abbrev relEquiv (X : SFT S) (ι : Type) [Finite ι] :
    (X ⟶ rel ι S) ≃ (X.X ⟶ PSpace ι) where
  toFun f := f.hom ≫ relSnd ι S
  invFun := relLift X
  left_inv := relLift_eta
  right_inv := relLift_snd X

lemma isProjective_iff_rel (X : SFT S) :
    IsProjective X.π ↔
      ∃ (ι : Type) (_ : Finite ι) (e : X ⟶ rel ι S), IsClosedImmersion e.hom := by
  constructor
  · intro h
    obtain ⟨ι, _, f, hf⟩ := h.embedding
    exact ⟨ι, ‹_›, relLift X f, hf⟩
  · rintro ⟨ι, _, e, he⟩
    refine ⟨ι, ‹_›, e.hom ≫ relSnd ι S, ?_⟩
    change IsClosedImmersion (relLift X (e.hom ≫ relSnd ι S)).hom
    rwa [relLift_eta]

section
variable (ι)

/-- Base change of projective space. -/
def relCart (g : S ⟶ T) : SFT.Cart g (rel ι S) (rel ι T) where
  hom := prod.map g (𝟙 _)
  pb := by
    change IsPullback (prod.map g (𝟙 _)) prod.fst prod.fst g
    refine .of_right ?_ (prod.map_fst ..) (IsPullback.of_hasBinaryProduct' _ _).flip
    rw [prod.map_snd, Category.comp_id, terminal.comp_from]
    exact (IsPullback.of_hasBinaryProduct' _ _).flip

@[reassoc (attr := simp)]
lemma relCart_snd (g : S ⟶ T) :
    (relCart ι g).hom ≫ relSnd ι T = relSnd ι S :=
  (prod.map_snd ..).trans (Category.comp_id _)

@[simp]
lemma relCart_id (S : Scheme.{0}) : relCart ι (𝟙 S) = SFT.Cart.id _ :=
  SFT.Cart.ext prod.map_id_id

lemma relCart_comp (g : S ⟶ T) (h : T ⟶ U) :
    relCart ι (g ≫ h) = (relCart ι g).comp (relCart ι h) := by
  apply SFT.Cart.ext
  apply (rel_pb ι U).hom_ext <;> simp

/-- The standard base change identifies with the relative projective space. -/
def relBaseChangeIso (g : S ⟶ T) : (rel ι T).baseChange g ≅ rel ι S :=
  ((rel ι T).cart g).iso (relCart ι g)

lemma comm_relBaseChangeIso (g : S ⟶ T) :
    ((rel ι T).cart g).Comm (relCart ι g) (relBaseChangeIso ι g).hom (𝟙 _) :=
  SFT.Cart.comm_iso ..

@[reassoc (attr := simp)]
lemma relBaseChangeIso_snd (g : S ⟶ T) :
    (relBaseChangeIso ι g).hom.hom ≫ relSnd ι S =
      ((rel ι T).cart g).hom ≫ relSnd ι T := by
  rw [← relCart_snd ι g, (comm_relBaseChangeIso ι g).eq_assoc]
  simp

end

lemma relCart_comm_iff {Y : SFT T} {g : S ⟶ T} (a : SFT.Cart g X Y)
    (u : X ⟶ rel ι S) (v : Y ⟶ rel ι T) :
    a.Comm (relCart ι g) u v ↔
      u.hom ≫ relSnd ι S = a.hom ≫ v.hom ≫ relSnd ι T := by
  constructor
  · intro h
    rw [← relCart_snd ι g, h.eq_assoc]
  · intro h
    unfold SFT.Cart.Comm
    exact (rel_pb ι T).hom_ext (by simp) (by simpa)

lemma relCart_comm_relLift {Y : SFT T} {g : S ⟶ T} (a : SFT.Cart g X Y)
    (f : Y.X ⟶ PSpace ι) :
    a.Comm (relCart ι g) (relLift X (a.hom ≫ f)) (relLift Y f) := by
  simp [relCart_comm_iff]

lemma baseChange_relLift (f : X.X ⟶ PSpace ι) (g : T ⟶ S) :
    (relLift X f).baseChange g ≫ (relBaseChangeIso ι g).hom =
      relLift (X.baseChange g) ((X.cart g).hom ≫ f) :=
  rel_ext (by simp)

variable {κ μ : Type} [Finite κ] [Finite μ]

/-- The S-relative version of an absolute morphism. -/
def relMap (S : Scheme.{0}) (f : PSpace ι ⟶ PSpace κ) : rel ι S ⟶ rel κ S :=
  relLift _ (relSnd ι S ≫ f)

@[reassoc (attr := simp)]
lemma relMap_snd (f : PSpace ι ⟶ PSpace κ) :
    (relMap S f).hom ≫ relSnd κ S = relSnd ι S ≫ f :=
  relLift_snd ..

lemma relCart_comm_relMap (g : S ⟶ T) (f : PSpace ι ⟶ PSpace κ) :
    (relCart ι g).Comm (relCart κ g) (relMap S f) (relMap T f) := by
  simp [relCart_comm_iff]

lemma relMap_pb (f : PSpace ι ⟶ PSpace κ) :
    IsPullback (relMap S f).hom (relSnd ι S) (relSnd κ S) f := by
  refine .of_right ?_ (relMap_snd f) (rel_pb κ S)
  rw [SFT.Hom.over, terminal.comp_from]
  exact rel_pb ..

@[simp]
lemma relMap_id : relMap S (𝟙 (PSpace ι)) = 𝟙 _ := rel_ext (by simp)

lemma relMap_comp (f : PSpace ι ⟶ PSpace κ) (g : PSpace κ ⟶ PSpace μ) :
    relMap S (f ≫ g) = relMap S f ≫ relMap S g :=
  rel_ext (by simp)

lemma relLift_relMap (f : X.X ⟶ PSpace ι) (g : PSpace ι ⟶ PSpace κ) :
    relLift X f ≫ relMap S g = relLift X (f ≫ g) :=
  rel_ext (by simp)

section Points

variable {A B : Type} [CommRing A] [CommRing B] {s : S.pt A}

/-- Projection to an absolute point. -/
def relPt (x : (rel ι S).pt s) : (PSpace ι).pt A :=
  (relSnd ι S).pt x.val

lemma relPt_injective : Function.Injective (relPt (ι := ι) (s := s)) :=
  fun x y h => Subtype.ext ((rel_pb ι S).pt_ext (x.property.trans y.property.symm) h)

def relPtLift (s : S.pt A) (x : (PSpace ι).pt A) : (rel ι S).pt s :=
  ⟨(rel_pb ι S).ptLift s x (by ext), (rel_pb ι S).ptLift_fst ..⟩

@[simp]
lemma relPt_lift (s : S.pt A) (x : (PSpace ι).pt A) : relPt (relPtLift s x) = x :=
  (rel_pb ι S).ptLift_snd s x (by ext)

@[simp]
lemma lift_relPt (x : (rel ι S).pt s) : relPtLift s (relPt x) = x :=
  relPt_injective (relPt_lift ..)

@[simps]
def relPtEquiv (ι : Type) [Finite ι] (s : S.pt A) :
    (rel ι S).pt s ≃ (PSpace ι).pt A where
  toFun := relPt
  invFun := relPtLift s
  left_inv := lift_relPt
  right_inv := relPt_lift s

@[simp]
lemma relPt_map (x : (rel ι S).pt s) (f : A →+* B) :
    relPt (x.map f) = (relPt x).map f := by simp [relPt]

@[simp]
lemma relPt_cast (x : (rel ι S).pt s) {s' : S.pt A} (e : s = s') :
    relPt (x.cast e) = relPt x := rfl

@[simp]
lemma relPt_relLift (f : X.X ⟶ PSpace ι) (x : X.pt s) :
    relPt ((relLift X f).pt x) = f.pt x.val := by
  rw [relPt, SFT.pt_val, ← Scheme.pt.pt_comp, relLift_snd]

@[simp]
lemma relPt_relMap (f : PSpace ι ⟶ PSpace κ) (x : (rel ι S).pt s) :
    relPt ((relMap S f).pt x) = f.pt (relPt x) := by
  rw [relMap, relPt_relLift, Scheme.pt.pt_comp]
  rfl

@[simp]
lemma relPt_relCart (g : S ⟶ T) (x : (rel ι S).pt s) :
    relPt ((relCart ι g).pt x) = relPt x := by
  rw [relPt, SFT.Cart.pt_val, ← Scheme.pt.pt_comp, relCart_snd]
  rfl

end Points

end AlgebraicGeometry.PSpace
