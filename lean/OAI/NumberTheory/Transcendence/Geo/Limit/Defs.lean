module

public import OAI.NumberTheory.Transcendence.Geo.Scheme.FP
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Inverse limits for spreading

A `Tower I` is a diagram of schemes indexed by a preorder, typically with top (apex).
For applications `I` has directed nonempty stages (all indices other than top),
and we take a good tower: qcqs, affine transition maps, apex limiting.
`stages I` is the filter on `I` for "eventually" (tails, *including* apex).
For example take `I = WithTop ℕ`, or one of its tails.

A morphism property `Spreads` if for a cartesian family of fp maps, holding at
the apex implies holding eventually.
-/

@[expose] public section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread

universe u

section Stages
variable (I : Type*) [Preorder I] [OrderTop I]

abbrev Stage := { i : I // i ≠ ⊤ }

/-- The non-apex indices are directed and nonempty. -/
class Stages : Prop where
  nonempty : Nonempty (Stage I)
  directed : IsDirectedOrder (Stage I)

attribute [instance] Stages.nonempty Stages.directed

/-- Filter of indices ≥ some stage (tails include apex). -/
def stages : Filter I := ⨅ i, ⨅ _ : i ≠ ⊤, 𝓟 (Set.Ici i)

variable {I} [Stages I]

lemma exists_stage (I : Type*) [Preorder I] [OrderTop I] [Stages I] :
    ∃ i : I, i ≠ ⊤ :=
  let i := Classical.ofNonempty (α := Stage I)
  ⟨i, i.property⟩

lemma exists_stage_ge_ge {i j : I} (hi : i ≠ ⊤) (hj : j ≠ ⊤) :
    ∃ k ≠ ⊤, i ≤ k ∧ j ≤ k :=
  let ⟨k, h⟩ := exists_ge_ge (α := Stage I) ⟨i, hi⟩ ⟨j, hj⟩; ⟨_, k.2, h⟩

lemma hasBasis_stages : (stages I).HasBasis (· ≠ ⊤) Set.Ici := by
  refine hasBasis_biInf_principal (S := {i : I | i ≠ ⊤}) ?_ (exists_stage I)
  intro i hi j hj
  obtain ⟨k, hk, hi', hj'⟩ := exists_stage_ge_ge hi hj
  exact ⟨k, hk, Set.Ici_subset_Ici.mpr hi', Set.Ici_subset_Ici.mpr hj'⟩

instance : (stages I).NeBot :=
  hasBasis_stages.neBot_iff.mpr fun _ => Set.nonempty_Ici

lemma eventually_stages {p : I → Prop} :
    (∀ᶠ i in stages I, p i) ↔ ∃ i ≠ ⊤, ∀ j, i ≤ j → p j :=
  hasBasis_stages.eventually_iff

lemma eventually_ge_stages {i : I} (hi : i ≠ ⊤) : ∀ᶠ j in stages I, i ≤ j :=
  eventually_stages.mpr ⟨i, hi, fun _ => id⟩

lemma _root_.Filter.Eventually.exists_stage {p : I → Prop} (h : ∀ᶠ i in stages I, p i) :
    ∃ i ≠ ⊤, p i := by
  obtain ⟨i, hi, hj⟩ := eventually_stages.mp h
  exact ⟨i, hi, hj _ le_rfl⟩

lemma _root_.Filter.Eventually.stage_top {p : I → Prop} (h : ∀ᶠ i in stages I, p i) :
    p ⊤ := by
  obtain ⟨_, _, hj⟩ := eventually_stages.mp h
  exact hj _ le_top

end Stages

lemma Stages.of (I : Type*) [Preorder I] [OrderTop I] (h : ∃ i : I, i ≠ ⊤)
    (d : ∀ i : I, i ≠ ⊤ → ∀ j, j ≠ ⊤ → ∃ k ≠ ⊤, i ≤ k ∧ j ≤ k) :
    Stages I where
  nonempty := ⟨⟨_, h.choose_spec⟩⟩
  directed := ⟨fun i j ↦ by
    obtain ⟨k, hk, h⟩ := d i i.2 j j.2
    exact ⟨⟨k, hk⟩, h⟩⟩

section
variable {I : Type*} [Preorder I] [Nonempty I] [IsDirectedOrder I]

instance : Stages (WithTop I) := by
  let a : I := Classical.ofNonempty
  refine .of _ ⟨↑a, WithTop.coe_ne_top⟩ ?_
  intro i hi j hj
  obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  obtain ⟨j, rfl⟩ := WithTop.ne_top_iff_exists.mp hj
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  exact ⟨↑k, WithTop.coe_ne_top, WithTop.coe_le_coe.mpr hik, WithTop.coe_le_coe.mpr hjk⟩

lemma tendsto_coe_stages : Tendsto (fun i : I => ↑i) atTop (stages (WithTop I)) := by
  refine hasBasis_stages.tendsto_right_iff.mpr ?_
  intro i hi
  obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  exact (eventually_ge_atTop i).mono fun _ => WithTop.coe_le_coe.mpr

end

/-- A diagram of schemes indexed contravariantly by a preorder. -/
structure Tower (I : Type u) [Preorder I] where
  obj : I → Scheme.{u}
  map : ∀ {i j : I}, i ≤ j → (obj j ⟶ obj i)
  map_refl (i : I) : map (le_refl i) = 𝟙 _
  map_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    map hjk ≫ map hij = map (hij.trans hjk)

variable {I J : Type u} [Preorder I] [Preorder J]

namespace Tower

attribute [simp] map_refl
attribute [reassoc (attr := simp)] map_comp

variable (X Y : Tower I) {Z : Tower I}

/-- Precompose. -/
@[implicit_reducible] def reindex (r : J → I) (hr : Monotone r) : Tower J where
  obj j := X.obj (r j)
  map h := X.map (hr h)
  map_refl _ := X.map_refl _
  map_comp _ _ := X.map_comp _ _

@[simp] lemma reindex_obj (r : J → I) (hr : Monotone r) (j : J) :
    (X.reindex r hr).obj j = X.obj (r j) := rfl

@[simp] lemma reindex_map (r : J → I) (hr : Monotone r) {i j} (h : i ≤ j) :
    (X.reindex r hr).map h = X.map (hr h) := rfl

/-- Constant tower. -/
@[implicit_reducible] def const (I : Type u) [Preorder I] (A : Scheme.{u}) : Tower I where
  obj _ := A
  map _ := 𝟙 A
  map_refl _ := rfl
  map_comp _ _ := Category.id_comp _

@[simp] lemma const_obj (A : Scheme.{u}) (i : I) : (const I A).obj i = A := rfl
@[simp] lemma const_map (A : Scheme.{u}) {i j : I} (h : i ≤ j) :
    (const I A).map h = 𝟙 A := rfl

/-- A natural transformation. -/
def Natural (f : ∀ i, X.obj i ⟶ Y.obj i) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j), X.map h ≫ f i = f j ≫ Y.map h

/-- A cartesian natural transformation. -/
def Cartesian (f : ∀ i, X.obj i ⟶ Y.obj i) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j), IsPullback (X.map h) (f j) (f i) (Y.map h)

section
variable {X Y} {f : ∀ i, X.obj i ⟶ Y.obj i} {g : ∀ i, Y.obj i ⟶ Z.obj i} {i j : I}

@[reassoc] lemma Natural.w (hf : X.Natural Y f) (h : i ≤ j) :
    X.map h ≫ f i = f j ≫ Y.map h := hf h

@[reassoc] lemma Cartesian.w (hf : X.Cartesian Y f) (h : i ≤ j) :
    X.map h ≫ f i = f j ≫ Y.map h := (hf h).w

lemma Cartesian.natural (hf : X.Cartesian Y f) : X.Natural Y f :=
  fun _ _ h ↦ hf.w h

lemma Natural.comp (hf : X.Natural Y f) (hg : Y.Natural Z g) :
    X.Natural Z (fun i => f i ≫ g i) := by
  intro i j h
  rw [hf.w_assoc h, hg.w h, Category.assoc]

lemma Cartesian.comp (hf : X.Cartesian Y f) (hg : Y.Cartesian Z g) :
    X.Cartesian Z (fun i => f i ≫ g i) :=
  fun _ _ h ↦ (hf h).paste_vert (hg h)

lemma Natural.cartesian (hf : X.Natural Y f)
    (hg : Y.Cartesian Z g) (hfg : X.Cartesian Z (fun i => f i ≫ g i)) :
    X.Cartesian Y f :=
  fun _ _ h ↦ (hfg h).of_bot (hf h) (hg h)

lemma Natural.cartesian_of_comp_eq (hf : X.Natural Y f)
    (hg : Y.Cartesian Z g) {a : ∀ i, X.obj i ⟶ Z.obj i} (ha : X.Cartesian Z a)
    (e : ∀ i, f i ≫ g i = a i) :
    X.Cartesian Y f :=
  hf.cartesian hg ((funext e).symm ▸ ha)

lemma cartesian_id (X : Tower I) : X.Cartesian X (fun _ => 𝟙 _) :=
  fun _ _ _ ↦ .of_vert_isIso ⟨by simp⟩

lemma Natural.reindex (hf : X.Natural Y f) (r : J → I) (hr : Monotone r) :
    (X.reindex r hr).Natural (Y.reindex r hr) (fun i => f (r i)) :=
  fun _ _ h ↦ hf (hr h)

lemma Cartesian.reindex (hf : X.Cartesian Y f) (r : J → I) (hr : Monotone r) :
    (X.reindex r hr).Cartesian (Y.reindex r hr) (fun i => f (r i)) :=
  fun _ _ h ↦ hf (hr h)

end

variable [OrderTop I]

/-- Restricted to stages, as a functor. -/
abbrev diagram : (Stage I)ᵒᵖ ⥤ Scheme.{u} where
  obj i := X.obj i.unop
  map f := X.map (leOfHom f.unop)
  map_id _ := X.map_refl _
  map_comp _ _ := (X.map_comp ..).symm

/-- The evident cone from the apex. -/
abbrev cone : Cone X.diagram where
  pt := X.obj ⊤
  π := {
    app := fun _ => X.map le_top
    naturality := fun _ _ _ => (Category.id_comp _).trans (X.map_comp ..).symm
  }

/-- The apex is the limit of the stages. -/
def Limiting : Prop := Nonempty (IsLimit X.cone)

/-- A tower is good if all its schemes are qcqs, all transition maps are affine, and
the apex is the limit over stages. -/
class Good : Prop where
  qc (i : I) : CompactSpace (X.obj i)
  qs (i : I) : QuasiSeparatedSpace (X.obj i)
  affine {i j : I} (h : i ≤ j) : IsAffineHom (X.map h)
  limiting : X.Limiting

attribute [instance] Good.qc Good.qs Good.affine

lemma limiting [X.Good] : X.Limiting := Good.limiting

noncomputable def isLimit [X.Good] : IsLimit X.cone := Classical.choice X.limiting

end Tower

/-- Compatibility with approximation. For cartesian fp maps of good towers,
if P holds for the map at the apex, it holds eventually. -/
class Spreads (P : MorphismProperty Scheme.{u}) : Prop where
  eventually {I : Type u} [Preorder I] [OrderTop I] [Stages I]
      {X Y : Tower I} [X.Good] [Y.Good] {f : ∀ i, X.obj i ⟶ Y.obj i}
      (hf : X.Cartesian Y f) (hlfp : ∀ i, LocallyOfFinitePresentation (f i))
      (hp : P (f ⊤)) :
    ∀ᶠ i in stages I, P (f i)

lemma Tower.Cartesian.spread [OrderTop I] [Stages I] {X Y : Tower I} [X.Good] [Y.Good]
    {f : ∀ i, X.obj i ⟶ Y.obj i} (hf : X.Cartesian Y f)
    (P : MorphismProperty Scheme.{u}) [Spreads P]
    (hlfp : ∀ i, LocallyOfFinitePresentation (f i)) (hp : P (f ⊤)) :
    ∀ᶠ i in stages I, P (f i) :=
  Spreads.eventually hf hlfp hp

instance (P Q : MorphismProperty Scheme.{u}) [Spreads P] [Spreads Q] :
    Spreads (P ⊓ Q) where
  eventually hf hl hp := (hf.spread P hl hp.1).and (hf.spread Q hl hp.2)

instance : Spreads @QuasiCompact where
  eventually _ _ _ := .of_forall fun _ => inferInstance

instance : Spreads @QuasiSeparated where
  eventually _ _ _ := .of_forall fun _ => inferInstance

instance : Spreads @LocallyOfFinitePresentation where
  eventually _ hl _ := .of_forall hl

instance : Spreads @LocallyOfFiniteType where
  eventually _ _ _ := .of_forall fun _ => inferInstance

instance : Spreads @IsFP where
  eventually _ _ _ := .of_forall fun _ => .mk

/-- Every finitely presented scheme over the limit descends. -/
class Approximation : Prop where
  descends {I : Type u} [Preorder I] [OrderTop I] [Stages I]
    (S : Tower I) [S.Good] {X : Scheme.{u}} (f : X ⟶ S.obj ⊤) [IsFP f] :
    ∀ᶠ i in stages I, ∃ (Y : Scheme.{u}) (g : Y ⟶ S.obj i) (a : X ⟶ Y),
      IsFP g ∧ IsPullback a f g (S.map le_top)

end OAI.NumberTheory.Transcendence.Spread
