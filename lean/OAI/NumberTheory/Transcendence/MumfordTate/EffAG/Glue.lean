module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Coherent
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import Mathlib.AlgebraicGeometry.Gluing

/-! # Gluing separated schemes from overlaps

To realize our finite certificates for presented schemes, we'll need a
convenience lemma for gluing. We work with separated schemes of finite
type over a ring R. Gluing is specified by a finite family of schemes and
closed overlaps mapping by open immersions into them. We test the
equivalence relation property on points with values in local rings.

Then we introduce a certificate (`Glue.Code`) for a frame kernel. Give a
finite family of affine charts, overlaps (also affine since we want
separated), and over each chart a coherent predicate for a would-be
frame. Require that each pairwise overlap is presented as a closed
subscheme of the product mapping by an open immersion into the first
chart. And on local points:

1. every chart point has a name;
2. names agree along overlaps;
3. two chart points sharing a name (same base) arise from the overlap.

This suffices for gluing, and the predicates descend to make a frame.
Conversely, any framed scheme gives rise to such a certificate. This
reduces search over all framed schemes to these certificates; their
validity check just needs validity of sequents and immersion tests.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective

variable {R A : Type} [CommRing R] [CommRing A]

namespace Glue

lemma closed_pair_iff {U V W : SchFT R} {p : W ⟶ U} {q : W ⟶ V}
    {X : Scheme} {i : U.X ⟶ X} {j : V.X ⟶ X} {π : X ⟶ Sp R}
    (h : IsPullback p.hom q.hom i j) (hi : i ≫ π = U.π) (hj : j ≫ π = V.π) :
    IsClosedImmersion (SFT.pair p q).hom ↔ IsClosedImmersion (pullback.mapDesc i j π) := by
  let f : W.X ⟶ pullback U.π V.π := (SFT.pair p q).hom
  have e : f = h.isoPullback.hom ≫ pullback.mapDesc i j π ≫ (pullback.congrHom hi hj).hom := by
    apply pullback.hom_ext <;> simp [pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.mapDesc]
    · exact SFT.pair_fst_hom p q
    · exact SFT.pair_snd_hom p q
  change IsClosedImmersion f ↔ _
  rw [e, MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion,
    MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion]

private lemma sep {X : Scheme} (π : X ⟶ Sp R) (c : X.OpenCover.{0})
    (h : ∀ i j, IsClosedImmersion (pullback.mapDesc (c.f i) (c.f j) π)) :
    IsSeparated π := by
  constructor
  apply IsZariskiLocalAtTarget.of_openCover (Scheme.Pullback.openCoverOfLeftRight c c π π)
  rintro ⟨i, j⟩
  let sq := pullback_map_diagonal_isPullback (c.f i) (c.f j) π
  have : IsClosedImmersion (pullback.snd (pullback.diagonal π) _) :=
    (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion sq.isoPullback.hom _).mp
      (by rw [sq.isoPullback_hom_snd]; exact h i j)
  exact this

/-- Two chart points match on an overlap. -/
def matchesOn {U V W : SchFT R} (p : W ⟶ U) (q : W ⟶ V)
    (x : U.X.pt A) (y : V.X.pt A) : Prop :=
  ∃ z, p.hom.pt z = x ∧ q.hom.pt z = y

/-- An open cover specified by pieces and overlaps. -/
structure Cover (R J : Type) [CommRing R] where
  U : J → SchFT R
  V : J → J → SchFT R
  l : ∀ i j, V i j ⟶ U i
  r : ∀ i j, V i j ⟶ U j
  imm : ∀ i j, IsOpenImmersion (l i j).hom
  closed : ∀ i j, IsClosedImmersion (SFT.pair (l i j) (r i j)).hom
  refl : ∀ {A : Type} [CommRing A] [IsLocalRing A] {i} (x : (U i).X.pt A),
    matchesOn (l i i) (r i i) x x
  symm : ∀ {A : Type} [CommRing A] [IsLocalRing A] {i j x} {y : (U j).X.pt A},
    matchesOn (l i j) (r i j) x y → matchesOn (l j i) (r j i) y x
  trans : ∀ {A : Type} [CommRing A] [IsLocalRing A] {i j k x} {y : (U j).X.pt A} {z},
    matchesOn (l i j) (r i j) x y → matchesOn (l j k) (r j k) y z →
      matchesOn (l i k) (r i k) x z

namespace Cover
variable {J : Type} (d : Cover R J)

attribute [local instance] imm

private abbrev p (i j) := (d.l i j).hom
private abbrev q (i j) := (d.r i j).hom

private abbrev rel {i j} : (d.U i).X.pt A → (d.U j).X.pt A → Prop :=
  matchesOn (d.l i j) (d.r i j)

private lemma unique {i j} {x : (d.U i).X.pt A} {y z : (d.U j).X.pt A}
    (h : d.rel x y) (h' : d.rel x z) : y = z := by
  obtain ⟨_, rfl, rfl⟩ := h
  obtain ⟨_, e, rfl⟩ := h'
  rw [(d.p i j).pt_injective e]

private lemma match_lr {i j} (x : (d.V i j).X.pt A) :
    d.rel ((d.p i j).pt x) ((d.q i j).pt x) :=
  ⟨x, rfl, rfl⟩

private lemma swap_ex (i j) : ∃ f, f ≫ d.p j i = d.q i j :=
  (d.p j i).lifts_of_localPt _ (by
    intro _ _ _ x
    obtain ⟨_, h, -⟩ := d.symm (d.match_lr x)
    exact ⟨_, h⟩)

private def swap (i j) := (d.swap_ex i j).choose

private lemma swap_p (i j) : d.swap i j ≫ d.p j i = d.q i j :=
  (d.swap_ex i j).choose_spec

private abbrev T (i j k) := pullback (d.p i j) (d.p i k)
private abbrev src (i j k) : d.T i j k ⟶ (d.U i).X :=
  pullback.fst _ _ ≫ d.p i j

private lemma turn_ex (i j k) :
    ∃ f : d.T i j k ⟶ d.T j k i, f ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ d.swap i j := by
  let g : d.T i j k ⟶ (d.U j).X := pullback.fst _ _ ≫ d.q i j
  obtain ⟨h, hh⟩ := (d.p j k).lifts_of_localPt g (by
    intro A _ _ x
    let H := IsPullback.of_hasPullback (d.p i j) (d.p i k)
    have h := d.match_lr ((pullback.fst (d.p i j) (d.p i k)).pt x)
    rw [H.pt_comm] at h
    obtain ⟨_, e, -⟩ := d.trans (d.symm h) (d.match_lr _)
    exact ⟨_, e.trans (Scheme.pt.pt_comp ..).symm⟩)
  exact ⟨_, pullback.lift_snd h _ (by rw [Category.assoc, d.swap_p]; exact hh)⟩

private def turn (i j k) := (d.turn_ex i j k).choose
private lemma turn_snd (i j k) :
    d.turn i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ d.swap i j :=
  (d.turn_ex i j k).choose_spec

private lemma turn_rel {i j k} (x : (d.T i j k).pt A) :
    d.rel ((d.src i j k).pt x) ((d.src j k i).pt ((d.turn i j k).pt x)) := by
  have h : d.turn i j k ≫ d.src j k i = pullback.fst _ _ ≫ d.q i j := by
    rw [src, pullback.condition, ← Category.assoc, d.turn_snd, Category.assoc, d.swap_p]
  rw [← Scheme.pt.pt_comp, h, Scheme.pt.pt_comp, Scheme.pt.pt_comp]
  exact d.match_lr _

private lemma cycle (i j k) :
    d.turn i j k ≫ d.turn j k i ≫ d.turn k i j = 𝟙 _ := by
  refine Scheme.Hom.ext_local_pt _ _ ?_
  intro _ _ _ x
  rw [Scheme.pt.pt_id, Scheme.pt.pt_comp, Scheme.pt.pt_comp]
  exact (d.src i j k).pt_injective (d.unique
    (d.trans (d.turn_rel x) (d.trans (d.turn_rel _) (d.turn_rel _))) (d.refl _))

private def data : Scheme.GlueData where
  J := J
  U i := (d.U i).X
  V z := (d.V z.1 z.2).X
  f := d.p
  f_id i := (d.p i i).isIso_of_localPt (by
    intro _ _ _
    refine ⟨(d.p i i).pt_injective, fun x => ?_⟩
    obtain ⟨_, h, -⟩ := d.refl x
    exact ⟨_, h⟩)
  f_open := d.imm
  t := d.swap
  t_id i := by
    rw [← cancel_mono (d.p i i), d.swap_p, Category.id_comp]
    exact Scheme.Hom.ext_local_pt _ _ (fun x => d.unique (d.match_lr x) (d.refl _))
  t' := d.turn
  t_fac := d.turn_snd
  cocycle := d.cycle

private def π : d.data.glued ⟶ Sp R :=
  Multicoequalizer.desc _ _ (fun i => (d.U i).π) (by
    rintro ⟨i, j⟩
    change d.p i j ≫ (d.U i).π = (d.swap i j ≫ d.p j i) ≫ _
    erw [d.swap_p]
    exact (d.l i j).over.trans (d.r i j).over.symm)

private def inc (i) : (d.U i).X ⟶ d.data.glued := d.data.ι i

private lemma inc_π (i) : d.inc i ≫ d.π = (d.U i).π :=
  Multicoequalizer.π_desc ..

private lemma pb (i j) : IsPullback (d.p i j) (d.q i j) (d.inc i) (d.inc j) := by
  rw [← d.swap_p]
  exact IsPullback.of_isLimit (d.data.vPullbackConeIsLimit i j)

variable [Finite J]

set_option backward.isDefEq.respectTransparency.types false in
private lemma sft : IsSFT d.π where
  toIsSeparated := sep _ d.data.openCover (fun i j =>
    (closed_pair_iff (d.pb i j) (d.inc_π i) (d.inc_π j)).mp (d.closed i j))
  toLocallyOfFiniteType := IsZariskiLocalAtSource.of_openCover d.data.openCover (fun i => by
    change LocallyOfFiniteType (d.inc i ≫ d.π)
    erw [d.inc_π]
    infer_instance)
  toQuasiCompact := by
    have : CompactSpace d.data.glued := by
      constructor
      have e : ⋃ i, Set.range (d.inc i) = Set.univ :=
        Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr (d.data.ι_jointly_surjective x))
      rw [← e]
      refine isCompact_iUnion (fun i => ?_)
      have := QuasiCompact.compactSpace_of_compactSpace (d.U i).π
      exact isCompact_range (d.inc i).continuous
    infer_instance

/-- Glue to an actual separated scheme with the expected overlaps. -/
lemma realize :
    ∃ (X : SchFT R) (f : ∀ i, d.U i ⟶ X),
      (∀ i, IsOpenImmersion (f i).hom) ∧ (∀ x : X.X, ∃ i, x ∈ Set.range (f i).hom) ∧
      ∀ i j, IsPullback (d.l i j).hom (d.r i j).hom (f i).hom (f j).hom := by
  have := d.sft
  exact ⟨⟨_, d.π⟩, fun i => ⟨d.inc i, d.inc_π i⟩, d.data.ι_isOpenImmersion,
    d.data.ι_jointly_surjective, d.pb⟩

end Cover

open PP AGFrame
/-- A finite description that can be checked by positive tests. -/
structure Code (R : Type) [CommRing R] where
  n : ℕ
  m : ℕ
  U : Fin m → AP R
  V : Fin m → Fin m → AP R
  l : ∀ i j, (V i j).obj ⟶ (U i).obj
  r : ∀ i j, (V i j).obj ⟶ (U j).obj
  tags : ∀ i, Expr (U i).eqns.Ring (Fin n)

namespace Code

variable (c : Code R)

def tag (i) : SchPred (c.U i).obj.X (Fin c.n) :=
  fun _ _ _ x => holds (c.tags i) ((c.U i).hom x)

/-- Conditions at a local ring and a point on the base. -/
def atBase [IsLocalRing A] (s : (Sp R).pt A) : Prop :=
  (∀ i (x : (c.U i).obj.pt s), ∃ a, c.tag i x.val a) ∧
  (∀ i j (z : (c.V i j).obj.pt s) a,
    c.tag i ((c.l i j).pt z).val a ↔ c.tag j ((c.r i j).pt z).val a) ∧
  (∀ i j (x : (c.U i).obj.pt s) (y : (c.U j).obj.pt s) a,
    c.tag i x.val a → c.tag j y.val a →
      ∃ z, (c.l i j).pt z = x ∧ (c.r i j).pt z = y)

def Valid : Prop :=
  (∀ i j, IsOpenImmersion (c.l i j).hom) ∧
  (∀ i j, IsClosedImmersion (SFT.pair (c.l i j) (c.r i j)).hom) ∧
  ∀ (A : Type) [CommRing A] [IsLocalRing A] (s : (Sp R).pt A), c.atBase s

namespace Valid

variable {c} (h : c.Valid)
include h

private abbrev rel (c : Code R) {i j} :=
  matchesOn (A := A) (c.l i j) (c.r i j)

section
variable [IsLocalRing A]

private lemma total {i} (x : (c.U i).obj.X.pt A) : ∃ a, c.tag i x a :=
  (h.2.2 _ _).1 i ⟨x, rfl⟩

variable {i j} {x : (c.U i).obj.X.pt A} {y : (c.U j).obj.X.pt A}

omit h [IsLocalRing A] in
private lemma base_eq (e : rel c x y) :
    (c.U i).obj.π.pt x = (c.U j).obj.π.pt y := by
  obtain ⟨_, rfl, rfl⟩ := e
  simp

private lemma stable (e : rel c x y) (a) :
    c.tag i x a ↔ c.tag j y a := by
  obtain ⟨z, rfl, rfl⟩ := e
  exact (h.2.2 _ _).2.1 i j ⟨z, rfl⟩ _

private lemma match_of {a} (e : (c.U i).obj.π.pt x = (c.U j).obj.π.pt y)
    (p : c.tag i x a) (q : c.tag j y a) : rel c x y := by
  obtain ⟨_, f, g⟩ := (h.2.2 _ _).2.2 i j ⟨x, e⟩ ⟨y, rfl⟩ a p q
  exact ⟨_, Subtype.ext_iff.mp f, Subtype.ext_iff.mp g⟩

end

private def cover : Cover R (Fin c.m) where
  U i := (c.U i).obj
  V i j := (c.V i j).obj
  l := c.l
  r := c.r
  imm := h.1
  closed := h.2.1
  refl x := (h.total x).elim (fun _ p => h.match_of rfl p p)
  symm {_} _ _ {_ _ x _} e := (h.total x).elim
    (fun _ p => h.match_of (base_eq e).symm ((h.stable e _).mp p) p)
  trans {_} _ _ {_ _ _ _ y _} e f := (h.total y).elim
    (fun _ p => h.match_of ((base_eq e).trans (base_eq f)) ((h.stable e _).mpr p)
      ((h.stable f _).mp p))

end Valid

/-- Frame kernel predicted by the code. -/
def predicted : Pred R (Fin c.n ⊕ Fin c.n) :=
  fun _ _ _ ρ a =>
    ∃ i, ∃ x : (c.U i).obj.pt (Sp.pt ρ),
      c.tag i x.val (a ∘ Sum.inl) ∧ c.tag i x.val (a ∘ Sum.inr)

def Describes (X : DSch R) : Prop :=
  (⟨c.n, c.predicted⟩ : Σ n, Pred R (Fin n ⊕ Fin n)) = ⟨_, ker X.obj⟩

lemma schDef_tag (i) : SchDef (c.tag i) :=
  SchDef.of_Definable (.expr _)

lemma Valid.realizable {c : Code R} (h : c.Valid) : ∃ X : DSch R, c.Describes X := by
  obtain ⟨X, f, imm, cov, pb⟩ :
    ∃ X : SchFT R, ∃ f : ∀ i, (c.U i).obj ⟶ X,
      (∀ i, IsOpenImmersion (f i).hom) ∧ (∀ x : X.X, ∃ i, x ∈ Set.range (f i).hom) ∧
      ∀ i j, IsPullback (c.l i j).hom (c.r i j).hom (f i).hom (f j).hom :=
    h.cover.realize
  let fr : AGFrame X := {
    arity := c.n
    names _ _ _ a x := ∃ i y, (f i).hom.pt y = x ∧ c.tag i y a
    exists_name _ _ _ x := by
      obtain ⟨i, p⟩ := cov x.support
      obtain ⟨y, rfl⟩ := (Scheme.pt.mem_range_pt_iff ..).mpr p
      obtain ⟨a, g⟩ := h.total y
      exact ⟨a, i, y, rfl, g⟩
    unique := by
      rintro _ _ _ _ _ _ e ⟨i, y, rfl, p⟩ ⟨j, z, rfl, q⟩
      obtain ⟨_, rfl, rfl⟩ := h.match_of (by simpa using e) p q
      exact (pb i j).pt_comm _
    definable _ _ _ x := (SchDef.any fun i => (c.schDef_tag i).ex (f i).hom) x }
  refine ⟨display X, congrArg (Sigma.mk c.n) (show c.predicted = ker X from pred_ext ?_)⟩
  intro _ _ _ ρ a
  simp only [AGFrame.ker, AGFrame.graph, SFT.id_hom, Scheme.pt.pt_id]
  constructor
  · rintro ⟨i, ⟨x, e⟩, a, b⟩
    exact ⟨_, by simpa, ⟨i, x, rfl, a⟩, i, x, rfl, b⟩
  · rintro ⟨_, e, ⟨i, x, rfl, a⟩, j, y, e', b⟩
    exact ⟨i, ⟨x, by simpa using e⟩, a, (h.stable
      ⟨_, (pb j i).ptLift_fst y x e', (pb j i).ptLift_snd ..⟩ _).mp b⟩

variable [IsNoetherianRing R]

private lemma overlap {U V : AP R} {X : SchFT R} (i : U.obj ⟶ X) (j : V.obj ⟶ X) :
    ∃ (W : AP R) (l : W.obj ⟶ U.obj) (r : W.obj ⟶ V.obj),
      IsPullback l.hom r.hom i.hom j.hom := by
  let Y : SchFT R := ⟨_, pullback.fst i.hom j.hom ≫ U.obj.π⟩
  have : IsAffine Y.X := isAffine_of_isAffineHom (pullback.mapDesc i.hom j.hom X.π)
  let l : Y ⟶ U.obj := ⟨pullback.fst _ _, rfl⟩
  let r : Y ⟶ V.obj := ⟨pullback.snd _ _, by
    change pullback.snd i.hom j.hom ≫ _ = pullback.fst _ _ ≫ _
    rw [← i.over, pullback.condition_assoc, j.over]⟩
  obtain ⟨W, ⟨e⟩⟩ := AP.exists_iso Y
  refine ⟨W, e.inv ≫ l, e.inv ≫ r,
    IsPullback.of_iso_pullback ⟨?_⟩ (asIso e.inv.hom) rfl rfl⟩
  change (_ ≫ pullback.fst _ _) ≫ _ = (_ ≫ pullback.snd _ _) ≫ _
  rw [Category.assoc, Category.assoc, pullback.condition]

lemma complete (X : SchFT R) [AGFrame X] :
    ∃ c : Code R, c.Valid ∧ c.Describes (display X) := by
  obtain ⟨d⟩ := (inferInstance : Nonempty (AGAtlas X))
  let U i := (d.chart i).P
  let f (i) : (U i).obj ⟶ X := (d.chart i).f
  have ho (i) : IsOpenImmersion (f i).hom := (d.chart i).immersion
  choose V l r pb using fun i j => overlap (f i) (f j)
  have hp (i) : ∃ e : Expr (U i).eqns.Ring (Vars X),
      Codes e (fun _ _ _ ρ a => names a ((f i).hom.pt (Sp.pt ρ))) :=
    ((schDef_names X).pull (f i).hom).definable
  choose tags ht using hp
  let c : Code R := ⟨arity X, d.n, U, V, l, r, tags⟩
  have he {A : Type} [CommRing A] [IsLocalRing A] {i : Fin c.m}
      (x : (c.U i).obj.X.pt A) (a) :
      c.tag i x a ↔ names (X := X) a ((f i).hom.pt x) := by
    have e : Sp.pt ((c.U i).hom x) = x := Sp.pt_toRingHom x
    exact (ht i _ a).trans (by dsimp only; rw [e])
  refine ⟨c, ⟨fun i j => MorphismProperty.of_isPullback (pb i j).flip (ho _),
    fun i j => (closed_pair_iff (pb i j) (f i).over (f j).over).mpr inferInstance,
    fun _ _ _ _ => ?_⟩, congrArg (Sigma.mk c.n)
      (show c.predicted = ker X from pred_ext ?_)⟩
  · simp only [atBase, he, SFT.pt_val]
    refine ⟨fun _ _ => exists_name _, fun i j z a => ?_, fun i j x y a hx hy => ?_⟩
    · exact iff_of_eq (congrArg (names a) ((pb i j).pt_comm _))
    · have e := AGFrame.unique (by simpa using x.property.trans y.property.symm) hx hy
      let z := (pb i j).ptLift _ _ e
      have p := (pb i j).ptLift_fst _ _ e
      refine ⟨⟨z, ?_⟩, Subtype.ext p, Subtype.ext ((pb i j).ptLift_snd _ _ e)⟩
      exact ((l i j).pt_over z).symm.trans (by rw [p]; exact x.property)
  · intro A _ _ ρ a
    simp only [predicted, he, AGFrame.ker, AGFrame.graph, SFT.id_hom, Scheme.pt.pt_id]
    constructor
    · rintro ⟨_, ⟨_, e⟩, p, q⟩
      exact ⟨_, by simpa, p, q⟩
    · rintro ⟨x, e, p, q⟩
      obtain ⟨i, y, rfl⟩ := d.cover_pt x
      exact ⟨i, ⟨y, by simpa using e⟩, p, q⟩

end Code

end Glue

end OAI.NumberTheory.Transcendence.Effective
