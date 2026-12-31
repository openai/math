module

public import OAI.NumberTheory.Langlands.Post
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.Meter.Read

/-!
# Frame operations and transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith MeasureTheory
open scoped Ac

variable {R S : Arith} {Y Y' : Type} [MeasurableSpace Y] [MeasurableSpace Y']
  {P : R.B}

section

variable (m : Label P Y)

structure IsProject (E : Set Y) (p : Mor P P) : Prop where
  idem : p ≫ₐ p = p
  range : (R.gen.map p).range = m.cell E
  ker : (R.gen.map p).ker = m.cell Eᶜ

def Integral : Prop :=
  ∀ E, MeasurableSet E → ∃ p, IsProject m E p

open Classical in
def project (E : Set Y) : Mor P P :=
  if h : ∃ p, IsProject m E p then h.choose else 0

theorem Integral.isProject {m : Label P Y} (h : Integral m) {E} (hE : MeasurableSet E) :
    IsProject m E (project m E) := by
  rw [project, dite_eq_left (h E hE)]
  exact (h E hE).choose_spec

end

/-- Action at positions 2 and 4. -/
def act24 {C : Ac} [SemTensor C] {P : C} (p : Mor (P ⊗ₒ P) (P ⊗ₒ P)) (X Y : C) :
    Mor ((X ⊗ₒ P) ⊗ₒ (Y ⊗ₒ P)) ((X ⊗ₒ P) ⊗ₒ (Y ⊗ₒ P)) :=
  (tInterchange ..).hom ≫ₐ aid (X ⊗ₒ Y) ⊗ₐ p ≫ₐ (tInterchange ..).inv

/-- Move padding inside frame. -/
def padIso {C : Ac} [SemTensor C] (X P N : C) : IsoA ((X ⊗ₒ P) ⊗ₒ N) ((X ⊗ₒ N) ⊗ₒ P) :=
  (tAssoc ..).trans (((IsoA.refl X).tensor (tBraid ..)).trans (tAssoc ..).symm)

def scalarPost (s : Scalar R) (m : TMap R S) : Scalar S :=
  fun x => m.cT.mapUnit (s x)

variable {G : Type} [MeasurableSpace G] [Division] {d d' : Type} [Fintype d] [Fintype d']
  (s : Scalar R) (r : Label (P ⊗ₒ P) G) (F : FramedList P d Y) (F' : FramedList P d' Y')

/-- Padding in pre-frame family (i.e. inside frame). -/
def FramedList.pad (N : R.B) : FramedList P d Y where
  A := F.A.post (tRight N)
  m := (F.m.cyl N).iso (padIso _ P N)

@[simp] theorem FramedList.map_id : F.map id measurable_id = F := by
  unfold FramedList.map
  simp

/-- Left commutation test at width. -/
def LeftComm (W : Width d) : Prop :=
  ∀ A E, MeasurableSet A → MeasurableSet E →
    let p := (tAssoc ..).inv ≫ₐ F.full.proj F.m A W ⊗ₐ aid P ≫ₐ (tAssoc ..).hom
    let q := aid (F.A W) ⊗ₐ project r E
    p ≫ₐ q = q ≫ₐ p

/-- Right commutation test at width. -/
def RightComm (W : Width d) : Prop :=
  ∀ A E, MeasurableSet A → MeasurableSet E →
    let p := aid P ⊗ₐ F.full.proj F.m A W
    let i := (tAssoc P (F.A W) P).symm.trans
      (((tBraid ..).tensor (.refl P)).trans (tAssoc ..))
    let q := i.hom ≫ₐ aid (F.A W) ⊗ₐ project r E ≫ₐ i.inv
    p ≫ₐ q = q ≫ₐ p

/-- Rules for a single valid list. -/
structure FrameRules : Prop where
  horizontal : s.Horizontal F.full
  map {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] (f : Y → Z) (hf : Measurable f) :
    (F.map f hf).Valid s r
  pad (N : R.B) (hn : 0 < brank N) : (F.pad N).Valid s r
  proj_pad (N : R.B) (hn : 0 < brank N) {E} (hE : MeasurableSet E) (W) :
    (F.pad N).full.proj (F.pad N).m E W =
      (padIso (F.A W) P N).inv ≫ₐ F.full.proj F.m E W ⊗ₐ aid N ≫ₐ (padIso ..).hom
  leftComm (W) : LeftComm r F W
  rightComm (W) : RightComm r F W
  iso {F' : FramedList P d Y} (h : F.IsIso F') : F'.Valid s r
  post {S : Arith} [S.Full] (m : TMap R S) (h : m.PreservesRank)
      {Q : S.B} (i : IsoA (m.bundleAF P) Q) :
    (F.post m h i).Valid (scalarPost s m) (postPair m h i i r)

structure SplitRules {X : Diagram (d ⊕ d') R.B} (i : TensorSplit F.full F'.full X) : Prop where
  paints : X.Paints ((F.weave F' r).iso (baseSplit i).symm)
  price (x y E) (h : MeasurableSet E) :
    F.crossPrice s F' r x y E = X.price ((F.weave F' r).iso (baseSplit i).symm) x y E

/-- Rules for a pair of valid lists. -/
structure PairRules : Prop where
  /-- Any splitting can be used for price. -/
  split {X} (h : s.Horizontal X) (i : TensorSplit F.full F'.full X) : SplitRules s r F F' i
  /-- Pair weave acts integrally on the tensor-product base. -/
  integral : Integral (F.weave F' r)
  project_rect {A B C} (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C) :
    project (F.weave F' r) ((A ×ˢ B) ×ˢ C) =
      project F.m A ⊗ₐ project F'.m B ≫ₐ act24 (project r C) _ _
  /-- It suffices to verify a price-density assertion on a generating
  π-system. -/
  extend {x y} {f} (hf : Integrable f (F.weave F' r).law)
      {M : Set (Set ((Y × Y') × G))} (hπ : IsPiSystem M) (h1 : Set.univ ∈ M)
      (hgen : MeasurableSpace.generateFrom M = (inferInstance : MeasurableSpace ((Y × Y') × G)))
      (h : ∀ E ∈ M, (F.crossPrice s F' r x y E).re =
        ∫ a in E, f a ∂(F.weave F' r).law) :
    ∀ E, MeasurableSet E →
      (F.crossPrice s F' r x y E).re = ∫ a in E, f a ∂(F.weave F' r).law
  map {Z Z' : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
      [MeasurableSpace Z'] [StandardBorelSpace Z'] (f : Y → Z) (g : Y' → Z')
      (hf : Measurable f) (hg : Measurable g) :
    let φ := Prod.map (Prod.map f g) (id : G → G)
    (F.map f hf).weave (F'.map g hg) r =
      (F.weave F' r).map φ ((hf.prodMap hg).prodMap measurable_id) ∧
    ∀ x y E, MeasurableSet E →
      (F.map f hf).crossPrice s (F'.map g hg) r x y E = F.crossPrice s F' r x y (φ ⁻¹' E)
  pad (N : R.B) (hn : 0 < brank N) :
    ((F.pad N).weave F' r).law = (F.weave F' r).law ∧
    ∀ x y E, MeasurableSet E →
      (F.pad N).crossPrice s F' r x y E = F.crossPrice s F' r x y E
  post {S : Arith} [S.Full] (m : Arith.Map R S)
      {Q : S.B} (i : IsoA (m.bundleAF P) Q) :
    let r₁ := postPair m.toTMap m.rank_eq i i r
    let s₁ := scalarPost s m.toTMap
    let F₁ := F.post m.toTMap m.rank_eq i
    let F₁' := F'.post m.toTMap m.rank_eq i
    (F₁.weave F₁' r₁).law = (F.weave F' r).law ∧
    ∀ x y E, MeasurableSet E →
      F₁.crossPrice s₁ F₁' r₁ x y E = F.crossPrice s F' r x y E


end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith MeasureTheory
open scoped Ac

variable [Division]

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  {R S : Arith} {P : R.B} {s : Scalar R} {r : Label (P ⊗ₒ P) (Rotation V)}
  (m : Arith.Map R S) {Q : S.B} (i : IsoA (m.bundleAF P) Q)

/-- Rules for transporting a reference to a strong extension. -/
structure ReferencePost {d : Type} [Fintype d] (F : Test P d V) (s : Scalar R)
    (r : Label (P ⊗ₒ P) (Rotation V)) : Prop where
  reference : Reference (scalarPost s m.toTMap) (postPair m.toTMap m.rank_eq i i r)
    (F.post m.toTMap m.rank_eq i)
  firm : Firm F → Firm (F.post m.toTMap m.rank_eq i)
  partner {d' : Type} [Fintype d'] {B : Test P d' V} (hB : Partner s r B F) :
    Partner (scalarPost s m.toTMap) (postPair m.toTMap m.rank_eq i i r)
      (B.post m.toTMap m.rank_eq i) (F.post m.toTMap m.rank_eq i)

end

/-- Arithmetic operations on framed lists. -/
class FrameAPI : Prop where
  clear_integral
    {R : Arith} [R.Full] {Y : Type} [MeasurableSpace Y] {P : R.B}
    {m : Label P Y} (hp : Bundle.Neutral P) (hm : Clear m) : Integral m
  project_iso
    {R : Arith} {Y : Type} [MeasurableSpace Y] {P Q : R.B}
    {m : Label P Y} (hm : Integral m) (i : IsoA P Q)
    {E} (hE : MeasurableSet E) :
    project (m.iso i) E = i.inv ≫ₐ project m E ≫ₐ i.hom
  project_post
    {R S : Arith} {Y : Type} [MeasurableSpace Y] {P : R.B}
    {m : Label P Y} (hm : Integral m) (f : AddMap R S) (h : f.PreservesRank)
    {E} (hE : MeasurableSet E) :
    project (postLabel f h m) E = f.bundleAF.map (project m E)
  frame
    {R : Arith} [R.Full] {d Y G : Type} [Fintype d] [MeasurableSpace Y] [StandardBorelSpace Y]
    [Group G] [MeasurableSpace G] [StandardBorelSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    {P : R.B} {s : Scalar R} {r : Label (P ⊗ₒ P) G} {F : FramedList P d Y}
    (hs : s.Valid) (hr : Edge r) (h : F.Valid s r) :
    FrameRules s r F
  pair
    {R : Arith} [R.Full] {d d' Y Y' G : Type} [Fintype d] [Fintype d']
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Y'] [StandardBorelSpace Y']
    [Group G] [MeasurableSpace G] [StandardBorelSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    {P : R.B} {s : Scalar R} {r : Label (P ⊗ₒ P) G}
    {F : FramedList P d Y} {F' : FramedList P d' Y'}
    (hs : s.Valid) (hr : Edge r) (h : F.Valid s r) (h' : F'.Valid s r) :
    PairRules s r F F'
  comm
    {R : Arith} [R.Full] {d Y G : Type} [Fintype d] [MeasurableSpace Y] [StandardBorelSpace Y]
    [Group G] [MeasurableSpace G] [StandardBorelSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    {P : R.B} {s : Scalar R} {r : Label (P ⊗ₒ P) G} {F : FramedList P d Y}
    (hs : s.Valid) (hr : Edge r) (ha : s.Horizontal F.A) (hp : F.full.Paints F.m) :
    (F.Comm r ↔ LeftComm r F 0) ∧ (F.Comm r ↔ RightComm r F 0)
  project_eq_proj
    {R : Arith} [R.Full] {d Y : Type} [Fintype d] [MeasurableSpace Y] [StandardBorelSpace Y]
    {A : Diagram d R.B} {y : Label (A 0) Y} {s : Scalar R}
    (hs : s.Valid) (ha : s.Horizontal A) (hy : A.Paints y) {E} (hE : MeasurableSet E) :
    project y E = A.proj y E 0
  post_edge
    {R S : Arith} [R.Full] [S.Full]
    {G : Type} [Group G] [MeasurableSpace G] [StandardBorelSpace G]
    [MeasurableMul₂ G] [MeasurableInv G]
    {P : R.B} {r : Label (P ⊗ₒ P) G} (hr : Edge r)
    (m : Arith.Map R S) (hm : m.Strong) {Q : S.B} (i : IsoA (m.bundleAF P) Q) :
    Edge (postPair m.toTMap m.rank_eq i i r)
  post_reference
    {R S : Arith} [R.Full] [S.Full]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    [FiniteDimensional ℝ V] [BorelSpace V]
    {d : Type} [Fintype d] {P : R.B} {s : Scalar R} {r : Label (P ⊗ₒ P) (Rotation V)}
    {F : Test P d V}
    (hs : s.Valid) (hr : Edge r) (h : Reference s r F)
    (m : Arith.Map R S) (hm : m.Strong) {Q : S.B} (i : IsoA (m.bundleAF P) Q) :
    ReferencePost m i F s r

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

