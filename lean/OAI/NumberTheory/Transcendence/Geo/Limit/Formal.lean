module

public import OAI.NumberTheory.Transcendence.Geo.Limit.Base
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Formal spreading arguments

Consequences of spreading morphisms and equalities, notably:
* descend a factorization with properties
* isomorphisms spread
* diagonal criterion for spreading (monos, separated, formally unramified)
* projective spreads, given closed immersions; quasi-projective, given immersions
-/

@[expose] public section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread

universe u

namespace Tower

variable {I : Type u} [Preorder I] [OrderTop I] [Stages I]
  {X Y Z : Tower I} [X.Good] [Y.Good]

lemma Cartesian.descends_with
    {f : ∀ i, Y.obj i ⟶ Z.obj i} (hf : Y.Cartesian Z f)
    (hf' : ∀ i, LocallyOfFinitePresentation (f i))
    {a : ∀ i, X.obj i ⟶ Z.obj i} (ha : X.Cartesian Z a)
    (ha' : ∀ i, LocallyOfFinitePresentation (a i))
    (b : X.obj ⊤ ⟶ Y.obj ⊤) (h : b ≫ f ⊤ = a ⊤)
    (P : MorphismProperty Scheme.{u}) [Spreads P] (hp : P b) :
    ∀ᶠ i in stages I, ∃ g : X.obj i ⟶ Y.obj i,
      g ≫ f i = a i ∧ IsPullback (X.map le_top) b g (Y.map le_top) ∧ P g := by
  obtain ⟨i,hi,hi'⟩ := (hf.descends_natural hf' ha.natural b h).exists_stage
  obtain ⟨g,hg,he,rfl⟩ := hi' hi
  have hc := hg.cartesian_of_comp_eq (hf.after hi) (ha.after hi) he
  have hg' (j) : LocallyOfFinitePresentation (g j) := by
    have : LocallyOfFinitePresentation (g j ≫ f j.val) := by rw [he]; exact ha' _
    exact IsFP.lfp_of_comp (g j) (f j.val)
  exact (eventually_after hi).mpr ((hc.spread P hg' hp).mono
    fun j hj => ⟨g j,he j,hc le_top,hj⟩)

lemma Cartesian.eventually_isIso
    {f : ∀ i, X.obj i ⟶ Y.obj i} (hf : X.Cartesian Y f)
    (hf' : ∀ i, LocallyOfFinitePresentation (f i)) (h : IsIso (f ⊤)) :
    ∀ᶠ i in stages I, IsIso (f i) := by
  obtain ⟨i,hi,hi'⟩ := (hf.descends_natural hf' (cartesian_id Y).natural (inv _)
    (IsIso.inv_hom_id _)).exists_stage
  obtain ⟨g,hg,he,ht⟩ := hi' hi
  refine (eventually_after hi).mpr (((hf.after hi).eventually_eq ?_
    ((hf.after hi).natural.comp hg) (cartesian_id _).natural ?_ ?_).mono
      fun j hj => ⟨g j, hj, he j⟩)
  · exact fun _ => inferInstance
  · intro j
    rw [Category.assoc, he, Category.id_comp]
    exact Category.comp_id (f j.val)
  · rw [ht]
    exact IsIso.hom_inv_id _

end Tower

instance : Spreads (@IsIso Scheme.{u} _) where
  eventually := Tower.Cartesian.eventually_isIso

instance : Spreads (MorphismProperty.isomorphisms Scheme.{u}) :=
  inferInstanceAs (Spreads (@IsIso Scheme.{u} _))

lemma Tower.Cartesian.diagonal {I : Type u} [Preorder I] {X Y : Tower I}
    {f : ∀ i, X.obj i ⟶ Y.obj i} (hf : X.Cartesian Y f) :
    X.Cartesian (pb hf.natural hf.natural) (fun i => pullback.diagonal (f i)) := by
  refine Natural.cartesian_of_comp_eq ?_ (hf.pb_fst _) (cartesian_id _) (fun _ => pullback.diagonal_fst _)
  intro i j h
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc,
      (natural_pb_fst _ _ h), ← Category.assoc, pullback.diagonal_fst, Category.id_comp]
  · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc,
      (natural_pb_snd _ _ h), ← Category.assoc, pullback.diagonal_snd, Category.id_comp]

instance (P : MorphismProperty Scheme.{u}) [Spreads P] : Spreads P.diagonal where
  eventually := by
    intro I _ _ _ X Y _ _ f hf hl hp
    have (i : I) : IsFP (f i) := .mk
    have := (hf.pb_fst hf.natural).good (fun _ => inferInstance)
    refine hf.diagonal.spread P (fun i => ?_) hp
    change LocallyOfFinitePresentation (pullback.diagonal (f i))
    have : LocallyOfFinitePresentation (pullback.diagonal (f i) ≫ pullback.fst _ _) := by
      rw [pullback.diagonal_fst]; infer_instance
    exact IsFP.lfp_of_comp _ (pullback.fst (f i) (f i))

lemma spreads_of_iff {P Q : MorphismProperty Scheme.{u}} [Spreads P]
    (h : ∀ {A B} (f : A ⟶ B) [IsFP f], P f ↔ Q f) : Spreads Q where
  eventually := by
    intro I _ _ _ X Y _ _ f hf hl hp
    have (i : I) : IsFP (f i) := .mk
    exact (hf.spread P hl ((h _).mpr hp)).mono fun _ => (h _).mp

set_option backward.isDefEq.respectTransparency false in
instance : Spreads (@Mono Scheme.{u} _) :=
  spreads_of_iff (P := MorphismProperty.diagonal (@IsIso Scheme _))
    fun f _ => pullback.isIso_diagonal_iff f

instance : Spreads (MorphismProperty.monomorphisms Scheme.{u}) :=
  inferInstanceAs (Spreads (@Mono Scheme.{u} _))

set_option backward.isDefEq.respectTransparency false in
instance [Spreads @IsClosedImmersion.{u}] : Spreads @IsSeparated.{u} := by
  rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
  infer_instance

instance [Spreads @IsOpenImmersion.{u}] : Spreads @FormallyUnramified.{u} :=
  spreads_of_iff (P := MorphismProperty.diagonal @IsOpenImmersion)
    fun f _ => show IsOpenImmersion (pullback.diagonal f) ↔ _ from
      ⟨fun _ => inferInstance, fun _ => inferInstance⟩

lemma Tower.Cartesian.descends_prod_lift {I : Type u} [Preorder I] [OrderTop I] [Stages I]
    {X Y : Tower I} [X.Good] [Y.Good]
    {f : ∀ i, X.obj i ⟶ Y.obj i} (hf : X.Cartesian Y f)
    (hl : ∀ i, LocallyOfFinitePresentation (f i))
    {B : Scheme.{u}} [IsFP (terminal.from B)] (a : X.obj ⊤ ⟶ B)
    (P : MorphismProperty Scheme.{u}) [Spreads P] (hp : P (prod.lift (f ⊤) a)) :
    ∀ᶠ i in stages I, ∃ g : X.obj i ⟶ B, X.map le_top ≫ g = a ∧ P (prod.lift (f i) g) := by
  have t := cartesian_const (I := I) (terminal.from B)
  have s : Y.Natural (const I (⊤_ Scheme)) (fun i => terminal.from (Y.obj i)) :=
    fun _ _ _ => terminal.hom_ext _ _
  let sq (i) := (IsPullback.of_hasBinaryProduct' (Y.obj i) B).flip
  let W := Tower.ofPullback t.natural s sq
  have h : W.Cartesian Y (fun _ => prod.fst) := t.ofPullback s sq
  have hfp (i) : IsFP (prod.fst : W.obj i ⟶ Y.obj i) :=
    MorphismProperty.of_isPullback (P := @IsFP) (sq i) (by infer_instance)
  have := h.good hfp
  filter_upwards [h.descends_with (fun i => (hfp i).toLocallyOfFinitePresentation)
    hf hl _ (prod.lift_fst _ _) P hp] with i hi
  obtain ⟨g,e,p,u⟩ := hi
  refine ⟨g ≫ prod.snd, ?_, ?_⟩
  · have m : W.map (le_top (a := i)) ≫ prod.snd = prod.snd :=
      (ofPullback_fst _ _ _ _).trans (Category.comp_id _)
    rw [← Category.assoc, p.w, Category.assoc, m]
    exact prod.lift_snd _ _
  · have k : prod.lift (f i) (g ≫ prod.snd) = g :=
      prod.hom_ext ((prod.lift_fst _ _).trans e.symm) (prod.lift_snd _ _)
    rw [k]
    exact u

lemma isFP_PSpace (ι : Type) [Finite ι] : IsFP (terminal.from (PSpace ι)) := by
  have : IsLocallyNoetherian (⊤_ Scheme.{0}) :=
    isLocallyNoetherian_of_isOpenImmersion
      (terminalIsTerminal.uniqueUpToIso specZIsTerminal).hom
  have : LocallyOfFinitePresentation (terminal.from (PSpace ι)) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact .mk

instance [Spreads @IsClosedImmersion.{0}] : Spreads @IsProjective where
  eventually := by
    intro I _ _ _ X Y _ _ f hf hl hp
    obtain ⟨ι, hι, g, hg⟩ := hp.embedding
    have := isFP_PSpace ι
    exact (hf.descends_prod_lift hl g (@IsClosedImmersion) hg).mono
      fun _ ⟨a, _, ha⟩ => ⟨ι, hι, a, ha⟩

instance [Spreads @IsImmersion.{0}] : Spreads @IsQuasiProjective where
  eventually := by
    intro I _ _ _ X Y _ _ f hf hl hp
    obtain ⟨ι, hι, g, hg⟩ := hp.embedding
    have := isFP_PSpace ι
    exact (hf.descends_prod_lift hl g (@IsImmersion) hg).mono
      fun _ ⟨a, _, ha⟩ => ⟨⟨ι, hι, a, ha⟩, inferInstance⟩

end OAI.NumberTheory.Transcendence.Spread
