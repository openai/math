module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.OpenSpec
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Point.CartNat
import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-!
# Rectangular Čech diagrams

An aligned cover uses the same index set across a diagram, respected
by all arrows (but squares need not be cartesian). Enlarge to cubes
by intersections termwise. The center is definitionally the input.
The construction works on diagrams of diagrams; here we give the
maps of rectangles for pulling back a cover along a natural transformation
and along a cartesian transformation over change of base.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cube

variable {S T : Scheme.{0}} {ι : Type} {J : Type*} [Category* J]

/-- Range criterion for a cube coming from an open cover. -/
def Covers (X : Cube ι ⥤ SFT S) : Prop :=
  (∀ a, IsOpenImmersion (X.map (stop a)).hom) ∧
  (∀ a x, x ∈ Set.range (X.map (stop a)).hom ↔
    ∀ i ∈ a.unop, x ∈ Set.range (leg X i).hom) ∧
  ∀ x, ∃ i, x ∈ Set.range (leg X i).hom

section

variable {X : Cube ι ⥤ SFT S}

private lemma stop_fac {a b} (f : a ⟶ b) (x) :
    (X.map (stop b)).hom ((X.map f).hom x) = (X.map (stop a)).hom x := by
  rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, ← X.map_comp,
    show f ≫ stop b = stop a from Subsingleton.elim ..]

lemma Covers.open_face (h : Covers X) {a b} (f : a ⟶ b) :
    IsOpenImmersion (X.map f).hom := by
  have := h.1
  have : IsOpenImmersion ((X.map f).hom ≫ (X.map (stop b)).hom) := by
    rw [← SFT.comp_hom, ← X.map_comp, show f ≫ stop b = stop a from Subsingleton.elim ..]
    exact h.1 a
  exact IsOpenImmersion.of_comp _ (X.map (stop b)).hom

lemma Covers.range_face (h : Covers X) {a b} (f : a ⟶ b) (x) :
    x ∈ Set.range (X.map f).hom ↔
      ∀ i ∈ a.unop, (X.map (stop b)).hom x ∈ Set.range (leg X i).hom := by
  have := h.1 b
  rw [← h.2.1 a]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y, (stop_fac f y).symm⟩
  · rintro ⟨y,e⟩
    exact ⟨y, (X.map (stop b)).hom.isOpenEmbedding.injective ((stop_fac f y).trans e)⟩

lemma Covers.isOpenCube (h : Covers X) : IsOpenCube X := by
  refine ⟨?_, fun _ => h.1 _, h.2.2⟩
  intro a b c d ab ac bd cd ha _
  have := h.open_face ac
  have := h.open_face bd
  refine SFT.isPullback_of_hom (IsOpenImmersion.isPullback _ _ _ _ ?_ ?_)
  · rw [← SFT.comp_hom, ← SFT.comp_hom, ← X.map_comp, ← X.map_comp,
      show ac ≫ cd = ab ≫ bd from Subsingleton.elim ..]
  · ext x
    change (X.map cd).hom x ∈ Set.range _ ↔ x ∈ Set.range _
    rw [h.range_face, h.range_face, stop_fac cd]
    have hx := (h.2.1 c _).mp (Set.mem_range_self x)
    constructor
    · intro H i hi
      exact (ha i hi).elim (H i) (hx i)
    · exact fun H _ hi => H _ (subset ab hi)

end

/-- Open piece with chosen operations for definitional computation. -/
structure Piece (A : SFT S) where
  src : SFT S
  inc : src ⟶ A
  [imm : IsOpenImmersion inc.hom]
  pre {X : Scheme} (f : A.X ⟶ X) : src.X ⟶ X
  pre_eq {X : Scheme} (f : A.X ⟶ X) : pre f = inc.hom ≫ f
  lift {X : Scheme} (f : X ⟶ A.X) (h : Set.range f ⊆ Set.range inc.hom) : X ⟶ src.X
  lift_eq {X : Scheme} (f : X ⟶ A.X) (h) : lift f h ≫ inc.hom = f

namespace Piece
attribute [instance] imm

variable {A : SFT S} {B : SFT T}

def full (A : SFT S) : Piece A where
  src := A
  inc := 𝟙 _
  pre f := f
  pre_eq _ := (Category.id_comp _).symm
  lift f _ := f
  lift_eq _ _ := Category.comp_id _

def opens [IsLocallyNoetherian S] (U : A.X.Opens) : Piece A where
  src := A.openSub U
  inc := A.openImm U
  pre f := U.ι ≫ f
  pre_eq _ := rfl
  lift f h := IsOpenImmersion.lift U.ι f h
  lift_eq _ _ := IsOpenImmersion.lift_fac ..

abbrev ran (P : Piece A) : A.X.Opens := P.inc.hom.opensRange

def between (P : Piece A) (Q : Piece B) (f : A.X ⟶ B.X) (h : P.ran ≤ f ⁻¹ᵁ Q.ran) :
    P.src.X ⟶ Q.src.X :=
  Q.lift (P.pre f) (by
    rw [P.pre_eq]
    rintro _ ⟨x,rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact h (show _ ∈ P.ran from ⟨x,rfl⟩))

@[reassoc]
lemma between_inc (P : Piece A) (Q : Piece B) (f : A.X ⟶ B.X) (h) :
    P.between Q f h ≫ Q.inc.hom = P.inc.hom ≫ f :=
  (Q.lift_eq ..).trans (P.pre_eq f)

variable {C : SFT S}

def arrow (P : Piece A) (Q : Piece C) (f : A ⟶ C) (h : P.ran ≤ f.hom ⁻¹ᵁ Q.ran) :
    P.src ⟶ Q.src :=
  ⟨P.between Q f.hom h, by
    rw [← Q.inc.over, P.between_inc_assoc, f.over, P.inc.over]⟩

@[reassoc]
lemma arrow_inc (P : Piece A) (Q : Piece C) (f : A ⟶ C) (h) :
    P.arrow Q f h ≫ Q.inc = P.inc ≫ f :=
  SFT.Hom.ext (P.between_inc _ _ h)

instance (P : Piece A) : Mono P.inc := SFT.mono_of_hom _

end Piece

structure Aligned (ι : Type) (X : J ⥤ SFT S) where
  U : ∀ j, ι → (X.obj j).X.Opens
  covers : ∀ j x, ∃ i, x ∈ U j i
  aligned : ∀ {j k} (f : j ⟶ k) i, U j i ≤ (X.map f).hom ⁻¹ᵁ U k i

namespace Aligned

variable {X : J ⥤ SFT S} (A : Aligned ι X)

def on (j : J) (a : Cube ι) := ⨅ i : a.unop, A.U j i

lemma mem_on (j : J) (a : Cube ι) (x) :
    x ∈ A.on j a ↔ ∀ i ∈ a.unop, x ∈ A.U j i := by
  change x ∈ ((A.on j a) : Set _) ↔ _
  rw [on, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  simp

section rectangle
variable [IsLocallyNoetherian S]

def piece (j : J) (a : Cube ι) : Piece (X.obj j) :=
  if a.unop.Nonempty then .opens (A.on j a) else .full _

lemma mem_piece (j : J) (a : Cube ι) (x) :
    x ∈ (A.piece j a).ran ↔ ∀ i ∈ a.unop, x ∈ A.U j i := by
  unfold piece
  split
  · change x ∈ (A.on j a).ι.opensRange ↔ _
    rw [Scheme.Opens.opensRange_ι, mem_on]
  · rename_i h
    exact iff_of_true ⟨x,rfl⟩ (fun i hi => (h ⟨i,hi⟩).elim)

/-- The map between the chosen open pieces for an edge of the rectangle. -/
def rectHom {p q : J × Cube ι} (f : p ⟶ q) :
    (A.piece p.1 p.2).src ⟶ (A.piece q.1 q.2).src :=
  (A.piece p.1 p.2).arrow (A.piece q.1 q.2) (X.map f.1)
    (fun x hx => (A.mem_piece q.1 q.2 ((X.map f.1).hom x)).mpr fun i hi =>
      A.aligned f.1 i ((A.mem_piece p.1 p.2 x).mp hx i (subset f.2 hi)))

lemma rectHom_inc {p q : J × Cube ι} (f : p ⟶ q) :
    rectHom A f ≫ (A.piece q.1 q.2).inc = (A.piece p.1 p.2).inc ≫ X.map f.1 :=
  Piece.arrow_inc _ _ _ _

@[implicit_reducible]
def rect : J × Cube ι ⥤ SFT S where
  obj p := (A.piece p.1 p.2).src
  map f := rectHom A f
  map_id p := (cancel_mono (A.piece p.1 p.2).inc).mp <| by
    rw [rectHom_inc A (𝟙 p), Category.id_comp]
    change (A.piece p.1 p.2).inc ≫ X.map (𝟙 p.1) = _
    rw [X.map_id, Category.comp_id]
  map_comp {p q r} f g := (cancel_mono (A.piece r.1 r.2).inc).mp <| calc
    rectHom A (f ≫ g) ≫ (A.piece r.1 r.2).inc =
        (A.piece p.1 p.2).inc ≫ X.map (f.1 ≫ g.1) := rectHom_inc A _
    _ = ((A.piece p.1 p.2).inc ≫ X.map f.1) ≫ X.map g.1 := by
      rw [X.map_comp, Category.assoc]
    _ = rectHom A f ≫ ((A.piece q.1 q.2).inc ≫ X.map g.1) :=
      (congrArg (fun a => a ≫ X.map g.1) (rectHom_inc A f).symm).trans (Category.assoc ..)
    _ = rectHom A f ≫ (rectHom A g ≫ (A.piece r.1 r.2).inc) :=
      congrArg (fun a => rectHom A f ≫ a) (rectHom_inc A g).symm
    _ = (rectHom A f ≫ rectHom A g) ≫ (A.piece r.1 r.2).inc := (Category.assoc ..).symm

theorem center_rect : center A.rect = X := rfl

abbrev inc (p : J × Cube ι) : A.rect.obj p ⟶ X.obj p.1 := (A.piece p.1 p.2).inc

@[reassoc] lemma rect_inc {p q} (f : p ⟶ q) :
    A.rect.map f ≫ A.inc q = A.inc p ≫ X.map f.1 :=
  Piece.arrow_inc _ _ _ _

lemma rect_stop (j : J) (a : Cube ι) :
    (vertex A.rect j).map (stop a) = (A.piece j a).inc := by
  have h := A.rect_inc (Prod.mkHom (𝟙 j) (stop a))
  change (vertex A.rect j).map (stop a) ≫ 𝟙 _ =
    (A.piece j a).inc ≫ X.map (𝟙 j) at h
  simpa using h

lemma mem_rect_stop (j : J) (a : Cube ι) (x : (X.obj j).X) :
    x ∈ Set.range ((vertex A.rect j).map (stop a)).hom ↔ x ∈ A.on j a := by
  rw [A.rect_stop, mem_on]
  exact A.mem_piece j a x

lemma mem_rect_leg (j : J) (i : ι) (x : (X.obj j).X) :
    x ∈ Set.range (leg (vertex A.rect j) i).hom ↔ x ∈ A.U j i := by
  rw [leg, A.mem_rect_stop, mem_on]
  simp

lemma covers_rect (j : J) : Covers (vertex A.rect j) := by
  refine ⟨fun a => ?_, fun a x => ?_, fun x => ?_⟩
  · rw [rect_stop]
    exact Piece.imm _
  · refine (A.mem_rect_stop j a x).trans ((A.mem_on ..).trans ?_)
    exact forall_congr' fun _ => forall_congr' fun _ => (A.mem_rect_leg ..).symm
  · obtain ⟨i,hi⟩ := A.covers j x
    exact ⟨i,(A.mem_rect_leg ..).mpr hi⟩

end rectangle

/-! ### Pullback of aligned covers -/

section

variable {Y : J ⥤ SFT T} (f : (Y ⋙ SFT.forget T) ⟶ X ⋙ SFT.forget S)

/-- For syntax. -/
abbrev underlyingAt (j : J) : (Y.obj j).X ⟶ (X.obj j).X := f.app j

@[reassoc]
lemma naturalityAt {j k} (g : j ⟶ k) :
    (Y.map g).hom ≫ underlyingAt f k = underlyingAt f j ≫ (X.map g).hom :=
  f.naturality g

def pull : Aligned ι Y where
  U j i := underlyingAt f j ⁻¹ᵁ A.U j i
  covers j x := A.covers j (underlyingAt f j x)
  aligned {j k} g i := by
    rw [← Scheme.Hom.comp_preimage, naturalityAt, Scheme.Hom.comp_preimage]
    exact (underlyingAt f j).preimage_mono (A.aligned g i)

lemma pull_on (j : J) (a : Cube ι) :
    (A.pull f).on j a = underlyingAt f j ⁻¹ᵁ A.on j a := by
  ext x
  exact ((A.pull f).mem_on j a x).trans (A.mem_on _ _ _).symm

variable [IsLocallyNoetherian S] [IsLocallyNoetherian T]

lemma pull_ran (j : J) (a : Cube ι) :
    ((A.pull f).piece j a).ran = underlyingAt f j ⁻¹ᵁ (A.piece j a).ran := by
  ext x
  exact ((A.pull f).mem_piece j a x).trans (A.mem_piece j a (underlyingAt f j x)).symm

def pullCmp (p : J × Cube ι) :
    ((A.pull f).rect.obj p).X ⟶ (A.rect.obj p).X :=
  Piece.between _ _ (underlyingAt f p.1) (A.pull_ran f p.1 p.2).le

instance (p : J × Cube ι) : IsOpenImmersion (A.inc p).hom :=
  Piece.imm _

lemma pullCmp_pb (p : J × Cube ι) :
    IsPullback (A.pullCmp f p) ((A.pull f).inc p).hom (A.inc p).hom (underlyingAt f p.1) :=
  IsOpenImmersion.isPullback _ _ _ _ (Piece.between_inc _ _ _ _).symm (A.pull_ran f ..).symm

@[reassoc] lemma inc_hom {p q} (g : p ⟶ q) :
    (A.rect.map g).hom ≫ (A.inc q).hom = (A.inc p).hom ≫ (X.map g.1).hom :=
  congrArg SFT.Hom.hom (A.rect_inc g)

lemma pullCmp_naturality {p q} (g : p ⟶ q) :
    ((A.pull f).rect.map g).hom ≫ A.pullCmp f q =
      A.pullCmp f p ≫ (A.rect.map g).hom := by
  rw [← cancel_mono (A.inc q).hom, Category.assoc, Category.assoc,
    (A.pullCmp_pb f q).w, inc_hom_assoc, inc_hom,
    (A.pullCmp_pb f p).w_assoc, naturalityAt]

end

section

variable {Y : J ⥤ SFT S} (j : Y ⟶ X)

abbrev pre : Aligned ι Y := A.pull (Functor.whiskerRight j _)

variable [IsLocallyNoetherian S]

def rectMap : (A.pre j).rect ⟶ A.rect where
  app p := ((A.pre j).piece _ _).arrow (A.piece _ _) (j.app p.1)
    (A.pull_ran (Functor.whiskerRight j _) p.1 p.2).le
  naturality _ _ g := SFT.Hom.ext (A.pullCmp_naturality (Functor.whiskerRight j _) g)

lemma rectMap_center (k : J) : (A.rectMap j).app (k,empty) = j.app k := rfl

lemma rectMap_pb (k : J) (a : Cube ι) :
    IsPullback ((A.rectMap j).app (k,a)).hom ((vertex (A.pre j).rect k).map (stop a)).hom
      ((vertex A.rect k).map (stop a)).hom ((A.rectMap j).app (k,empty)).hom := by
  rw [(A.pre j).rect_stop, A.rect_stop]
  exact A.pullCmp_pb (Functor.whiskerRight j _) (k,a)

end

section

variable {Y : J ⥤ SFT T} {u : T ⟶ S} (m : SFT.CartNat u Y X)

abbrev base : Aligned ι Y := A.pull m.toNat

variable [IsLocallyNoetherian S] [IsLocallyNoetherian T]

def rectBase : SFT.CartNat u (A.base m).rect A.rect where
  app p := ⟨A.pullCmp m.toNat p, by
    rw [← (A.inc p).over, ← ((A.base m).inc p).over]
    exact (A.pullCmp_pb m.toNat p).paste_vert (m.app p.1).pb⟩
  comm g := A.pullCmp_naturality m.toNat g

end

end Aligned
end OAI.NumberTheory.Transcendence.Cube

namespace OAI.NumberTheory.Transcendence.Cube.Aligned

open CategoryTheory AlgebraicGeometry

/-! ### Existence of sufficiently local aligned covers -/

variable {S : Scheme.{0}} [IsAffine S]

lemma inter_arrow {X Y : SFT S} {U : X.X.Opens} {V : Y.X.Opens}
    (f : X ⟶ Y) (hu : IsAffineOpen U) (hv : IsAffineOpen V) :
    IsAffineOpen (U ⊓ f.hom ⁻¹ᵁ V) := by
  have : IsAffine U := hu
  have : IsAffineHom (U.ι ≫ f.hom) := IsAffineHom.of_comp _ Y.π
  have h := hv.preimage (U.ι ≫ f.hom)
  rw [Scheme.Hom.comp_preimage, ← U.ι.isAffineOpen_iff_of_isOpenImmersion,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at h
  exact h

private lemma interFamily {X : Scheme} {K : Type*} [Finite K] {V : K → X.Opens}
    (h : ∀ (k : K) (U : X.Opens), IsAffineOpen U → IsAffineOpen (U ⊓ V k))
    (k : K) (hk : IsAffineOpen (V k)) :
    IsAffineOpen (⨅ i, V i) := by
  classical
  let := Fintype.ofFinite K
  have main (s : Finset K) : IsAffineOpen (V k ⊓ ⨅ i ∈ s, V i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hk
    | @insert i s _ ih =>
      rw [Finset.iInf_insert, inf_comm (V i), ← inf_assoc]
      exact h i _ ih
  simpa [inf_of_le_right (iInf_le V k)] using main Finset.univ

lemma affine_on {ι : Type} {J : Type*} [Category* J] {X : J ⥤ SFT S}
    (A : Aligned ι X) (j : J) (h : ∀ i, IsAffineOpen (A.U j i))
    {a : Cube ι} (ha : a.unop.Nonempty) :
    IsAffineOpen (A.on j a) := by
  obtain ⟨i,hi⟩ := ha
  refine interFamily ?_ ⟨i,hi⟩ (h i)
  intro k U hu
  exact inter_arrow (𝟙 (X.obj j)) hu (h k)

variable {J : Type} [SmallCategory J] [Finite J] [∀ j k : J, Finite (j ⟶ k)]
    (X : J ⥤ SFT S)
    (P : ∀ j, (X.obj j).X.Opens → Prop)
    (localize : ∀ j, ∀ s : Set (X.obj j).X, s.Finite →
      ∃ u : (X.obj j).X.Opens, s ⊆ u ∧ IsAffineOpen u ∧ P j u)
include localize

private lemma around (t : J) (x : (X.obj t).X) :
    ∃ v : ∀ j, (X.obj j).X.Opens, x ∈ v t ∧
      (∀ (j k) (f : j ⟶ k), v j ≤ (X.map f).hom ⁻¹ᵁ v k) ∧
      ∀ j, IsAffineOpen (v j) ∧ ∃ u, v j ≤ u ∧ P j u := by
  choose u hu ha hp using fun j =>
    localize j _ (Set.finite_range (fun f : t ⟶ j => (X.map f).hom x))
  let v j := ⨅ g : (k : J) × (j ⟶ k), (X.map g.2).hom ⁻¹ᵁ u g.1
  have mem (j) (y) : y ∈ v j ↔ ∀ (k : J) (g : j ⟶ k), (X.map g).hom y ∈ u k := by
    change y ∈ (v j : Set _) ↔ _
    rw [show v j = ⨅ g : (k : J) × (j ⟶ k), (X.map g.2).hom ⁻¹ᵁ u g.1 from rfl,
      TopologicalSpace.Opens.coe_iInf, Set.mem_iInter, Sigma.forall]
    rfl

  refine ⟨v, (mem _ _).mpr (fun k g => hu k ⟨g,rfl⟩), ?_, ?_⟩
  · intro j k f y hy
    refine (mem k ((X.map f).hom y)).mpr (fun l g => ?_)
    rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, ← X.map_comp]
    exact (mem _ _).mp hy l _
  · intro j
    have e : (X.map (𝟙 j)).hom ⁻¹ᵁ u j = u j := by rw [X.map_id]; rfl
    constructor
    · apply interFamily _ ⟨j,𝟙 _⟩ (show IsAffineOpen ((X.map (𝟙 j)).hom ⁻¹ᵁ u j) from e.symm ▸ ha j)
      exact fun g U h => inter_arrow (X.map g.2) h (ha _)
    · refine ⟨_,?_,hp j⟩
      rw [← e]
      exact iInf_le_of_le ⟨j,𝟙 _⟩ le_rfl

/-- If any finite subset is contained in a good affine, can find
an aligned cover by affines contained in good affines. -/
lemma exists_fine :
    ∃ (ι : Type) (_ : Fintype ι) (A : Aligned ι X),
      ∀ j (a : Cube ι), a.unop.Nonempty →
        IsAffineOpen (A.on j a) ∧ ∃ u, A.on j a ≤ u ∧ P j u := by
  choose v hv hmap hp using around X P localize
  have aux (j : J) : ∃ s : Finset (X.obj j).X,
      Set.univ ⊆ ⋃ x ∈ s, (v j x j : Set (X.obj j).X) := isCompact_univ.elim_finite_subcover
    (fun x => (v j x j : Set (X.obj j).X))
    (fun x => (v j x j).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hv j x⟩)
  choose s hs using aux
  let A : Aligned ((j : J) × (s j)) X := {
    U j i := v i.1 i.2 j
    covers j x := by
      obtain ⟨y,hy,hx⟩ := Set.mem_iUnion₂.mp (hs j (Set.mem_univ x))
      exact ⟨⟨j,⟨y,hy⟩⟩,hx⟩
    aligned g i := hmap i.1 i.2 _ _ g
  }
  refine ⟨_, Fintype.ofFinite _, A, fun j a ha =>
    ⟨A.affine_on j (fun i => (hp i.1 i.2 j).1) ha, ?_⟩⟩
  obtain ⟨i,hi⟩ := ha
  obtain ⟨u,le,h⟩ := (hp i.1 i.2 j).2
  exact ⟨u, iInf_le_of_le ⟨i,hi⟩ le, h⟩

end OAI.NumberTheory.Transcendence.Cube.Aligned
