module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Compact
public import OAI.NumberTheory.Transcendence.Geo.Topos.OverMap
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Continuity criterion for towers of point-tested sites

We specialize `SiteTower.Coherent` to `OverSite`. The main application is
schemes: stages are qcqs schemes with a cone, also qcqs; sites are small
étale sites; the extra morphism property `Q` on charts is finite
presentation. The hypotheses then reduce to standard spreading-out facts.
See `OverTower.coherent_of_cone`.

We also give a more general criterion `OverTower.coherent` for use in
primitive comparison. Here the stages are mapped to by an arbitrary tip,
not necessarily also an `OverSite`. Also the property `Q` need not give
enough charts at any individual stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory CategoryTheory.Limits Opposite Sh OverPoint

universe u v w

variable {C : Type u} [Category.{0} C] {P Q : MorphismProperty C}
  {ι : Type u} {Z : ι → C}

namespace OverChart

variable {X : C}

/-- Coverage by a family above a given base point. -/
def Covers {α : Type*} {V : α → OverChart P X} {U : OverChart P X}
    (f : ∀ i, V i ⟶ U) (p : OverPoint Z X) : Prop :=
  ∀ x : p.Lift U.hom, ∃ (i : α) (y : p.Lift (V i).hom), y.res (f i) = x

lemma covers_iff {α : Type*} {V : α → OverChart P X} {U : OverChart P X}
    (f : ∀ i, V i ⟶ U) (p : OverPoint Z X) :
    Covers f p ↔ ∀ x : p.Lift U.hom, ∃ i, Nonempty (x.up.Lift (f i).left) := by
  constructor
  · intro h x
    obtain ⟨i, y, rfl⟩ := h x
    exact ⟨i, ⟨y.hom, rfl⟩⟩
  · intro h x
    obtain ⟨i, y⟩ := h x
    obtain ⟨y⟩ := y
    exact ⟨i, ⟨y.hom, by rw [← (f i).w, y.fac_assoc]; exact x.fac⟩,
      Lift.ext y.fac⟩

lemma covers_all_iff {α : Type*} {V : α → OverChart P X} {U : OverChart P X}
    (f : ∀ i, V i ⟶ U) :
    (∀ p : OverPoint Z X, Covers f p) ↔
      ∀ y : OverPoint Z U.left, ∃ i, Nonempty (y.Lift (f i).left) := by
  simp only [covers_iff]
  exact ⟨fun h y => h _ (y.taut _), fun h _ x => h x.up⟩

/-- Translate coverage on an image using a cartesian square for U. -/
lemma covers_image_iff {α : Type*} {V : α → OverChart P X} {U : OverChart P X}
    (f : ∀ i, V i ⟶ U) {X' U' : C} {a : X' ⟶ X}
    {u : U' ⟶ X'} {b : U' ⟶ U.left}
    (h : IsPullback b u U.hom a) :
    (∀ p : OverPoint Z X', Covers f (p.push a)) ↔
      ∀ y : OverPoint Z U', ∃ i, Nonempty ((y.push b).Lift (f i).left) := by
  simp only [covers_iff]
  constructor
  · exact fun H y => H _ ((y.taut _).map h.toCommSq)
  · intro H p x
    obtain ⟨x, rfl⟩ := (Lift.map_bijective h).surjective x
    exact H x.up

/-- Translate coverage on an image using cartesian squares for U and V over U. -/
lemma covers_image_iff_of_isPullback {α : Type*} {V : α → OverChart P X} {U : OverChart P X}
    (f : ∀ i, V i ⟶ U) {X' U' : C} {a : X' ⟶ X}
    {u : U' ⟶ X'} {b : U' ⟶ U.left}
    (h : IsPullback b u U.hom a) {V' : α → C} {c : ∀ i, V' i ⟶ (V i).left}
    {v : ∀ i, V' i ⟶ U'}
    (h' : ∀ i, IsPullback (c i) (v i) (f i).left b) :
    (∀ p : OverPoint Z X', Covers f (p.push a)) ↔
      ∀ y : OverPoint Z U', ∃ i, Nonempty (y.Lift (v i)) := by
  rw [covers_image_iff f h]
  exact forall_congr' fun y => exists_congr fun i => (Lift.equiv y (h' i)).nonempty_congr.symm

end OverChart

variable [HasPullbacks C]
  [P.IsMultiplicative] [P.IsStableUnderBaseChange] [P.HasOfPostcompProperty P]

namespace OverSite

variable (P Z)

/-- Enough charts satisfying Q. -/
def DenseCharts (Q : MorphismProperty C) (X : C) : Prop :=
  ∀ (U : OverChart P X) (p : OverPoint Z X) (x : p.Lift U.hom),
    ∃ (V : OverChart P X) (i : V ⟶ U) (y : p.Lift V.hom), Q V.hom ∧ y.res i = x

/-- The chosen charts are compact. -/
def CompactCharts (Q : MorphismProperty C) (X : C) : Prop :=
  ∀ (U : OverChart P X), Q U.hom → ((OverSite P Z X).yon U).Compact

variable {P} {X Y : C} {U : OverChart P X} {V : OverChart P Y}
  {a : Y ⟶ X} {b : V.left ⟶ U.left}

def squarePiece (h : CommSq b V.hom U.hom a) :
    Piece (map P Z a) ((OverSite P Z X).yon U) ((OverSite P Z Y).yon V) :=
  .chart (square Z h)

def pullbackInv (h : IsPullback b V.hom U.hom a) :
    ((map P Z a).pullSh ((OverSite P Z X).yon U)).Hom ((OverSite P Z Y).yon V) where
  app p := (Lift.equiv p h).symm
  map := by
    change ((map P Z a).pullSheets ((OverSite P Z X).chart U)).Map _ _
    rw [Geom.pull_chart]
    apply from_over_pullback h
    exact ((OverSite P Z Y).chart_good_id V).congr fun p x =>
      ((Lift.equiv p h).symm_apply_apply x).symm

lemma compact_pull (h : IsPullback b V.hom U.hom a)
    (hv : ((OverSite P Z Y).yon V).Compact) :
    ((map P Z a).pullSh ((OverSite P Z X).yon U)).Compact :=
  hv.image (squarePiece Z h.toCommSq).hom (fun _ => (Lift.map_bijective h).surjective)

lemma CompactCharts.pull [Q.IsStableUnderBaseChange] {Z : ι → C}
    (hc : CompactCharts P Z Q Y) (a : Y ⟶ X) (U : OverChart P X) (hu : Q U.hom) :
    ((map P Z a).pullSh ((OverSite P Z X).yon U)).Compact :=
  compact_pull Z (U.isPullback a)
    (hc (U.pull a) (MorphismProperty.pullback_snd _ _ hu))

variable {Z}

/-- Locally a piece is represented by a square. -/
lemma refine_piece
    (k : Piece (map P Z a) ((OverSite P Z X).yon U) ((OverSite P Z Y).yon V))
    {p : OverPoint Z Y} (x : p.Lift V.hom) :
    ∃ (V' : OverChart P Y) (i : V' ⟶ V) (x' : p.Lift V'.hom)
      (b : V'.left ⟶ U.left) (h : CommSq b V'.hom U.hom a), x'.res i = x ∧
      ∀ q (y : Lift q V'.hom), k.app q (y.res i) = y.map h := by
  have h : ((map P Z a).over U).Good (U := V) k.app := by
    rw [← Geom.pull_chart]
    exact k.hom.map.good
  obtain ⟨V', x', i, e, b, w, h'⟩ := h p x
  exact ⟨V', i, x', b, w, e, fun q y => congrFun (congrFun h' q) y⟩

end OverSite

lemma Sh.Piece.lift_chart {S : Site} {T : Site} {f : Geom T S}
    {U V : S.Obj} {W : T.Obj}
    (b : Piece f (S.yon U) (T.yon W)) (i : V ⟶ U)
    {p : T.pt} (x : T.ptOver W p) (y : S.ptOver V (f p)) (h : S.map i (f p) y = b.app p x) :
    ∃ (W' : T.Obj) (j : W' ⟶ W) (x' : T.ptOver W' p) (c : Piece f (S.yon V) (T.yon W')),
      T.map j p x' = x ∧ c.app p x' = y ∧
      ∀ q z, b.app q (T.map j q z) = S.map i (f q) (c.app q z) := by
  let s : (f.over U).Sec W := ⟨b.app, by rw [← f.pull_chart]; exact b.map⟩
  obtain ⟨W', x', j, w, e, e', e'', _⟩ := f.lift_pair s s x i i y h.symm h.symm
  exact ⟨W', j, x', .chart w, e, e', e''⟩

variable {I : Type w} [Preorder I]

variable (P Z) in
/-- Cone of sites over a diagram. -/
structure OverTower (X : Iᵒᵖ ⥤ C) where
  tip : Site.{v}
  proj (i : I) : Geom tip (OverSite P Z (X.obj (op i)))
  proj_comp {i j : I} (h : i ≤ j) :
    (OverSite.map P Z (X.map (homOfLE h).op)).comp (proj j) = proj i

namespace OverTower

variable {X : Iᵒᵖ ⥤ C} (D : OverTower P Z X)

abbrev tower : SiteTower I where
  obj i := OverSite P Z (X.obj (op i))
  tip := D.tip
  step h := OverSite.map P Z (X.map (homOfLE h).op)
  proj := D.proj
  step_refl i := by simp
  step_trans h h' := by rw [← OverSite.map_comp, ← X.map_comp]; rfl
  step_proj := D.proj_comp

variable (Q)

/-- Finite effective descent of coverage between basis charts. -/
def Descend : Prop :=
  ∀ (i : I) (U : OverChart P (X.obj (op i))) (_ : Q U.hom) (n : ℕ)
    (V : Fin n → OverChart P (X.obj (op i))) (_ : ∀ l, Q (V l).hom)
    (f : ∀ l, V l ⟶ U),
    (∀ p, OverChart.Covers f (D.proj i p)) →
    ∃ (j : I) (h : i ≤ j),
      ∀ p : OverPoint Z (X.obj (op j)),
        OverChart.Covers f (p.push (X.map (homOfLE h).op))

/-- Compactness of basis charts after pullback to the tip. -/
def Compact : Prop :=
  ∀ (i : I) (U : OverChart P (X.obj (op i))), Q U.hom →
    ((D.proj i).pullSh ((D.tower.obj i).yon U)).Compact

variable {i : I} {U : OverChart P (X.obj (op i))} {W : D.tip.Obj} {p : D.tip.pt}

/-- A point in a tip chart W mapping to a stage chart U can be accessed
through a basis chart V at a later stage. -/
def Reached (b : Piece (D.proj i) ((D.tower.obj i).yon U) (D.tip.yon W))
    (x : D.tip.ptOver W p) : Prop :=
  ∃ (j : I) (h : i ≤ j) (V : OverChart P (X.obj (op j))) (g : V.left ⟶ U.left)
    (d : ((D.proj j).pullSh ((D.tower.obj j).yon V)).Hom (D.tip.yon W))
    (y : Lift (D.proj j p) V.hom),
    Q V.hom ∧ CommSq g V.hom U.hom (X.map (homOfLE h).op) ∧ d p y = x ∧
    ∀ q (z : Lift (D.proj j q) V.hom), (b.app q (d q z)).up = z.up.push g

/-- Germ access at all pairs of charts. -/
def Access : Prop :=
  ∀ (i : I) (U : OverChart P (X.obj (op i))) (W : D.tip.Obj)
    (b : Piece (D.proj i) ((D.tower.obj i).yon U) (D.tip.yon W))
    (p : D.tip.pt) (x : D.tip.ptOver W p), D.Reached Q b x

variable {D Q}

/-- Reaching a refinement suffices. -/
theorem reached_of_refinement {U' : OverChart P (X.obj (op i))} {W' : D.tip.Obj}
    {b : Piece (D.proj i) ((D.tower.obj i).yon U) (D.tip.yon W)} {x : D.tip.ptOver W p}
    (f : U' ⟶ U) (r : W' ⟶ W)
    {b' : Piece (D.proj i) ((D.tower.obj i).yon U') (D.tip.yon W')} {x' : D.tip.ptOver W' p}
    (h : ∀ q z, b.app q (D.tip.map r q z) = (b'.app q z).res f)
    (hx : D.tip.map r p x' = x)
    (H : D.Reached Q b' x') : D.Reached Q b x := by
  obtain ⟨j, e, V, g, d, y, hV, hg, rfl, hd⟩ := H
  refine ⟨j, e, V, g ≫ f.left, (D.tip.yonMap r).comp d, y, hV,
    ⟨by rw [Category.assoc, f.w, hg.w]⟩, hx, fun q z => ?_⟩
  change (b.app q (D.tip.map r q (d q z))).up = _
  erw [h, Lift.res_up, hd, push_comp]

theorem reached_of_restrict {W' : D.tip.Obj}
    {b : Piece (D.proj i) ((D.tower.obj i).yon U) (D.tip.yon W)} {x : D.tip.ptOver W p}
    (r : W' ⟶ W)
    {b' : Piece (D.proj i) ((D.tower.obj i).yon U) (D.tip.yon W')} {x' : D.tip.ptOver W' p}
    (h : ∀ q z, b.app q (D.tip.map r q z) = b'.app q z)
    (hx : D.tip.map r p x' = x)
    (H : D.Reached Q b' x') : D.Reached Q b x :=
  reached_of_refinement (𝟙 U) r
    (fun q z => (h q z).trans (Lift.ext (Category.comp_id _).symm)) hx H

theorem access_of_dense (dense : ∀ i, OverSite.DenseCharts P Z Q (X.obj (op i)))
    (H : ∀ (i : I) (U : OverChart P (X.obj (op i))), Q U.hom →
      ∀ (W : D.tip.Obj)
        (b : Piece (D.proj i) ((D.tower.obj i).yon U) (D.tip.yon W))
        (p : D.tip.pt) (x : D.tip.ptOver W p), D.Reached Q b x) :
    D.Access Q := by
  intro i U W b p x
  obtain ⟨V, f, y, hv, e⟩ := dense i U _ (b.app p x)
  obtain ⟨W', r, x', b', hx, _, h⟩ := b.lift_chart f x y e
  exact reached_of_refinement f r h hx (H i V hv W' b' p x')

/-! ## The presentation -/

namespace Presentation

variable {j k : I}

abbrev pulled (U : OverChart P (X.obj (op i))) (h : i ≤ j) :=
  U.pull (X.map (homOfLE h).op)

variable (Q) in
/-- A neighborhood under U: a chart satisfying Q, and a square to U. -/
structure Nb (D : OverTower P Z X) (U : OverChart P (X.obj (op i))) (h : i ≤ j) where
  chart : (D.tower.obj j).Obj
  prop : Q chart.hom
  g : chart.left ⟶ U.left
  w : CommSq g chart.hom U.hom (X.map (homOfLE h).op)

namespace Nb

variable {h : i ≤ j} (s : Nb Q D U h)

abbrev V := (D.tower.obj j).yon s.chart

abbrev map : Piece (D.tower.step h) ((D.tower.obj i).yon U) s.V :=
  OverSite.squarePiece Z s.w

def f : s.chart ⟶ pulled U h :=
  (OverChart.factor (U.isPullback _) s.w).choose

lemma f_fac : s.f.left ≫ U.fst _ = s.g :=
  (OverChart.factor (U.isPullback _) s.w).choose_spec

lemma image (p) (x : Lift p s.chart.hom) :
    (x.res s.f).map (U.isPullback _).toCommSq = s.map.app p x :=
  Lift.ext <| show (x.hom ≫ s.f.left) ≫ U.fst _ = x.hom ≫ s.g by
    rw [Category.assoc, f_fac]

lemma covers_iff {n} (t : Fin n → Nb Q D U h) (p : OverPoint Z (X.obj (op j))) :
    OverChart.Covers (fun l => (t l).f) p ↔
      ∀ x, ∃ l y, (t l).map.app p y = x := by
  constructor
  · intro hc x
    obtain ⟨x, rfl⟩ := (Lift.map_bijective (U.isPullback _)).surjective x
    obtain ⟨l, y, rfl⟩ := hc x
    exact ⟨l, y, ((t l).image p y).symm⟩
  · intro hc x
    obtain ⟨l, y, e⟩ := hc (x.map (U.isPullback _).toCommSq)
    exact ⟨l, y, (Lift.map_bijective (U.isPullback _)).injective (((t l).image p y).trans e)⟩

variable [Q.IsStableUnderBaseChange]

theorem descend (desc : D.Descend Q) (hu : Q U.hom)
    {n} (t : Fin n → Nb Q D U h)
    (cov : ∀ q x, ∃ l y, (t l).map.app (D.proj j q) y = x) :
    ∃ (k : I) (e : j ≤ k), ∀ p x, ∃ l y, (t l).map.app (D.tower.step e p) y = x :=
  (desc j (pulled U h) (MorphismProperty.pullback_snd _ _ hu) n _
    (fun l => (t l).prop) (fun l => (t l).f)
    (fun q => (covers_iff t _).mpr (cov q))).imp
    (fun _ => Exists.imp fun _ hc p => (covers_iff t _).mp (hc p))

end Nb

omit [HasPullbacks C] [P.IsMultiplicative] [P.IsStableUnderBaseChange]
  [P.HasOfPostcompProperty P] in
lemma combine {h : i ≤ j} {e : j ≤ k} {T : OverChart P (X.obj (op j))}
    {V : OverChart P (X.obj (op k))}
    {g : T.left ⟶ U.left} {r : V.left ⟶ T.left}
    (w : CommSq g T.hom U.hom (X.map (homOfLE h).op))
    (w' : CommSq r V.hom T.hom (X.map (homOfLE e).op)) :
    CommSq (r ≫ g) V.hom U.hom (X.map (homOfLE (h.trans e)).op) :=
  ⟨by rw [Category.assoc, w.w, ← Category.assoc, w'.w, Category.assoc, ← X.map_comp]; rfl⟩

theorem advance [Q.IsStableUnderBaseChange] {h : i ≤ j} (e : j ≤ k) (s : Nb Q D U h) :
    ∃ (t : Nb Q D U (h.trans e)) (c : Piece (D.tower.step e) s.V t.V),
      (∀ z, s.map.total (c.total z) = t.map.total z) ∧
      (∀ p, Function.Surjective (c.app p)) := by
  have pb := s.chart.isPullback (X.map (homOfLE e).op)
  refine ⟨⟨pulled s.chart e, MorphismProperty.pullback_snd _ _ s.prop, _,
      combine s.w pb.toCommSq⟩,
    OverSite.squarePiece Z pb.toCommSq, fun ⟨p, y⟩ => ?_,
    fun _ => (Lift.map_bijective pb).surjective⟩
  exact (Lift.sigmaEquiv U.hom).injective (y.up.push_comp _ _).symm

theorem germ (access : D.Access Q)
    (h : i ≤ j) (T : (D.tower.obj j).Obj) (W : D.tip.Obj)
    (a : Piece (D.tower.step h) ((D.tower.obj i).yon U) ((D.tower.obj j).yon T))
    (b : Piece (D.proj j) ((D.tower.obj j).yon T) (D.tip.yon W))
    (p : D.tip.pt) (x : D.tip.ptOver W p) :
    ∃ (k : I) (e : j ≤ k) (s : Nb Q D U (h.trans e))
      (c : Piece (D.tower.step e) ((D.tower.obj j).yon T) s.V)
      (d : ((D.proj k).pullSh s.V).Hom (D.tip.yon W))
      (y : s.V (D.proj k p)),
      (∀ z, a.total (c.total z) = s.map.total z) ∧
      (∀ q z, b.total ⟨q, d q z⟩ = c.total ⟨D.proj k q, z⟩) ∧
      d p y = x := by
  -- Represent a near b(x).
  obtain ⟨T', f, t, g, w, ht, ha⟩ := OverSite.refine_piece a (b.app p x)
  obtain ⟨W', r, x', b', hx, _, hb⟩ := b.lift_chart f x t ht
  obtain ⟨k, e, V, l, d, y, hv, w', rfl, hd⟩ := access j T' W' b' p x'
  refine ⟨k, e, ⟨V, hv, _, combine w w'⟩,
    (OverSite.squarePiece Z w').post ((D.tower.obj j).yonMap f),
    (D.tip.yonMap r).comp d, y, ?_, ?_, hx⟩
  · rintro ⟨q, z⟩
    apply (Lift.sigmaEquiv U.hom).injective
    change (a.app _ ((z.map w').res f)).up = z.up.push (l ≫ g)
    erw [ha, Lift.up_map, Lift.up_map, push_comp]
  · intro q z
    apply (Lift.sigmaEquiv T.hom).injective
    change (b.app q (D.tip.map r q (d q z))).up = (z.up.push l).push f.left
    erw [hb]
    exact congrArg (·.push f.left) (hd q z)

variable [Q.IsMultiplicative] [Q.IsStableUnderBaseChange] [Q.HasOfPostcompProperty Q]

theorem common_chart {A : C} {S T L : OverChart P A} (hs : Q S.hom)
    (ht : Q T.hom) (hl : Q L.hom) (f : S ⟶ L) (g : T ⟶ L) :
    ∃ (R : OverChart P A) (a : R ⟶ S) (b : R ⟶ T),
      Q R.hom ∧ a.left ≫ f.left = b.left ≫ g.left ∧
      ∀ (p : OverPoint Z A) (x : p.Lift S.hom) (y : p.Lift T.hom),
        x.res f = y.res g → ∃! z : p.Lift R.hom, z.res a = x ∧ z.res b = y := by
  have hg : Q g.left := Q.of_postcomp _ _ hl (by rw [g.w]; exact ht)
  refine ⟨⟨_, pullback.fst f.left g.left ≫ S.hom,
      P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ g.prop) S.prop⟩,
    ⟨pullback.fst _ _, rfl⟩, ⟨pullback.snd _ _, ?_⟩,
    Q.comp_mem _ _ (MorphismProperty.pullback_fst _ _ hg) hs, pullback.condition,
    fun p x y e => ?_⟩
  · change _ = pullback.fst _ _ ≫ S.hom
    rw [← g.w, ← pullback.condition_assoc, f.w]
  · refine ⟨⟨pullback.lift x.hom y.hom (congrArg Lift.hom e),
        (pullback.lift_fst_assoc ..).trans x.fac⟩,
      ⟨Lift.ext (pullback.lift_fst ..), Lift.ext (pullback.lift_snd ..)⟩,
      fun _ hz => Lift.ext (pullback.hom_ext ?_ ?_)⟩
    · exact (congrArg Lift.hom hz.1).trans (pullback.lift_fst ..).symm
    · exact (congrArg Lift.hom hz.2).trans (pullback.lift_snd ..).symm

theorem inter (hu : Q U.hom) {h : i ≤ j} (s t : Nb Q D U h) :
    ∃ (r : Nb Q D U h) (a : r.V.Hom s.V) (b : r.V.Hom t.V),
      (∀ p z, s.map.app p (a p z) = r.map.app p z) ∧
      (∀ p z, t.map.app p (b p z) = r.map.app p z) ∧
      (∀ p x y, s.map.app p x = t.map.app p y → ∃! z, a p z = x ∧ b p z = y) := by
  obtain ⟨R, a, b, hr, he, hc⟩ := common_chart (Z := Z) s.prop t.prop
    (MorphismProperty.pullback_snd _ _ hu) s.f t.f
  have eg : a.left ≫ s.g = b.left ≫ t.g := by
    rw [← s.f_fac, ← t.f_fac, ← Category.assoc, ← Category.assoc, he]
  refine ⟨⟨R, hr, a.left ≫ s.g, ⟨by rw [Category.assoc, s.w.w, a.w_assoc]⟩⟩,
    (D.tower.obj j).yonMap a, (D.tower.obj j).yonMap b,
    fun p z => Lift.ext (Category.assoc z.hom _ _), ?_, ?_⟩
  · exact fun p z => Lift.ext ((Category.assoc z.hom b.left t.g).trans
      (congrArg (z.hom ≫ ·) eg.symm))
  · intro p x y e
    exact hc p x y ((Lift.map_bijective (U.isPullback _)).injective
      (((s.image p x).trans e).trans (t.image p y).symm))

end Presentation

open Presentation

variable [Q.IsMultiplicative] [Q.IsStableUnderBaseChange] [Q.HasOfPostcompProperty Q]

variable (Q) in
def Basis (D : OverTower P Z X) (i : I) (F : Sh.{_, 0} (D.tower.obj i)) : Prop :=
  ∃ U : OverChart P (X.obj (op i)), Q U.hom ∧ F = (D.tower.obj i).yon U

lemma withBasis [IsDirectedOrder I] (access : D.Access Q) (compact : D.Compact Q)
    (desc : D.Descend Q) : D.tower.WithBasis (D.Basis Q) := by
  rintro i _ ⟨U, hu, rfl⟩
  exact ⟨{
    N := Nb Q D U
    V := Nb.V
    map := Nb.map
    mem := fun s => ⟨s.chart, s.prop, rfl⟩
    inter := inter hu
    germ := germ access
    compact := D.tower.compact_of_tip Nb.map (compact i U hu)
      advance (Nb.descend desc hu) }⟩

/-- The general over-tower criterion for coherence. -/
theorem coherent [IsDirectedOrder I] (access : D.Access Q) (compact : D.Compact Q)
    (desc : D.Descend Q) : D.tower.Coherent := by
  refine ⟨_, withBasis access compact desc, fun i =>
    ⟨_, ⟨OverChart.unit _ _, Q.id_mem _, rfl⟩, fun p => ?_⟩⟩
  exact ⟨⟨⟨⟨p.hom, Category.comp_id _⟩⟩, fun x =>
    Lift.ext ((Category.comp_id _).symm.trans x.fac)⟩⟩

end OverTower

namespace OverTower

variable {X : Iᵒᵖ ⥤ C} (c : Cone X)

variable (P Z) in
abbrev ofCone : OverTower P Z X where
  tip := OverSite P Z c.pt
  proj i := OverSite.map P Z (c.π.app (op i))
  proj_comp h := by rw [← OverSite.map_comp, c.w]

/-- Relative approximation. A square over the projection with verticals in
R descends on the left (cartesian square), with an intervening square
still having verticals in R. -/
def Approximates (R : MorphismProperty C) : Prop :=
  ∀ (i : I) (U W : C) (u : U ⟶ X.obj (op i)) (w : W ⟶ c.pt) (f : W ⟶ U),
    R u → R w → f ≫ u = w ≫ c.π.app (op i) →
    ∃ (j : I) (h : i ≤ j) (V : C) (v : V ⟶ X.obj (op j)) (g : W ⟶ V) (b : V ⟶ U),
      R v ∧ IsPullback g w v (c.π.app (op j)) ∧
      b ≫ u = v ≫ X.map (homOfLE h).op ∧ g ≫ b = f

variable {c} {i : I}

theorem reached_square (approx : Approximates c (P ⊓ Q))
    {U : OverChart P (X.obj (op i))} {W : OverChart P c.pt}
    (hu : Q U.hom) (hw : Q W.hom)
    {f : W.left ⟶ U.left} (hf : CommSq f W.hom U.hom (c.π.app (op i)))
    {p : OverPoint Z c.pt} (x : p.Lift W.hom) :
    (ofCone P Z c).Reached Q (OverSite.squarePiece Z hf) x := by
  obtain ⟨j, h, V, v, g, b, ⟨hv, hv'⟩, hg, hb, e⟩ :=
    approx i _ _ U.hom W.hom f ⟨U.prop, hu⟩ ⟨W.prop, hw⟩ hf.w
  refine ⟨j, h, ⟨V, v, hv⟩, b, OverSite.pullbackInv Z hg, Lift.equiv p hg x, hv', ⟨hb⟩,
    (Lift.equiv p hg).symm_apply_apply x, ?_⟩
  intro q z
  change (((Lift.equiv q hg).symm z).up.push f) = _
  obtain ⟨t, rfl⟩ := (Lift.equiv q hg).surjective z
  rw [Equiv.symm_apply_apply, Lift.equiv_apply, Lift.up_map, ← push_comp, e]

theorem access_cone (approx : Approximates c (P ⊓ Q))
    (dense : ∀ i, OverSite.DenseCharts P Z Q (X.obj (op i)))
    (dense_tip : OverSite.DenseCharts P Z Q c.pt) :
    (ofCone P Z c).Access Q := by
  apply access_of_dense dense
  intro i U hu W b p x
  obtain ⟨W', r, x', f, w, hx, hb⟩ := OverSite.refine_piece b x
  apply reached_of_restrict r (b' := OverSite.squarePiece Z w) hb hx
  obtain ⟨W'', r', x'', hw, hx⟩ := dense_tip W' p x'
  have w' : CommSq (r'.left ≫ f) W''.hom U.hom (c.π.app (op i)) :=
    ⟨by rw [Category.assoc, w.w, r'.w_assoc]⟩
  exact reached_of_restrict r' (b' := OverSite.squarePiece Z w')
    (fun q z => Lift.ext (Category.assoc z.hom r'.left f)) hx
    (reached_square approx hu hw w' x'')

variable [Q.IsMultiplicative] [Q.IsStableUnderBaseChange] [Q.HasOfPostcompProperty Q]

/-- Coherence for the over-sites of a diagram with a cone. Hypotheses:

* A dense class of charts (those satisfying the extra property Q).
* At the cone point, these charts are compact.
* Relative approximation: if U is a dense-class chart at stage i and W
  is such a chart over the tip, with a square W → U, then W descends over U
  to a dense-class chart at some stage above i.
* Descent of finite coverage: if a finite family Vₗ → U among dense-class
  charts at stage i covers above all test points coming from the tip, then
  the same holds with the tip replaced by some later stage.

For all these hypotheses "dense-class chart" just means a chart satisfying
Q, i.e., a map satisfying P and Q. -/
theorem coherent_of_cone [IsDirectedOrder I]
    (dense : ∀ i, OverSite.DenseCharts P Z Q (X.obj (op i)))
    (dense_tip : OverSite.DenseCharts P Z Q c.pt)
    (compact_tip : OverSite.CompactCharts P Z Q c.pt)
    (approx : Approximates c (P ⊓ Q))
    (desc : (ofCone P Z c).Descend Q) :
    (ofCone P Z c).tower.Coherent :=
  coherent (access_cone approx dense dense_tip)
    (fun i => compact_tip.pull (c.π.app (op i))) desc

end OverTower

namespace SiteTower

variable (D : SiteTower I)

/-- Replace transition maps by equal ones. -/
abbrev copyMaps
    (step : ∀ {i j : I}, i ≤ j → Geom (D.obj j) (D.obj i))
    (proj : ∀ i, Geom D.tip (D.obj i))
    (he : ∀ {i j} (h : i ≤ j), step h = D.step h) (he' : ∀ i, proj i = D.proj i) :
    SiteTower I where
  obj := D.obj
  tip := D.tip
  step := step
  proj := proj
  step_refl i := by rw [he, D.step_refl]
  step_trans _ _ := by rw [he, he, he, D.step_trans]
  step_proj _ := by rw [he, he', he', D.step_proj]

lemma copyMaps_eq
    (step : ∀ {i j : I}, i ≤ j → Geom (D.obj j) (D.obj i))
    (proj : ∀ i, Geom D.tip (D.obj i))
    (he : ∀ {i j} (h : i ≤ j), step h = D.step h) (he' : ∀ i, proj i = D.proj i) :
    D.copyMaps step proj he he' = D := by
  have : @step = @D.step := by funext i j h; exact he h
  subst step
  have := funext he'
  subst proj
  rfl

end SiteTower

namespace OverTower

variable (I)

/-- Coherence for a constant site over a directed set. -/
theorem coherent_const [IsDirectedOrder I]
    [Q.IsMultiplicative] [Q.IsStableUnderBaseChange] [Q.HasOfPostcompProperty Q]
    {A : C} (dense : OverSite.DenseCharts P Z Q A)
    (compact : OverSite.CompactCharts P Z Q A) :
    (SiteTower.const I (OverSite P Z A)).Coherent := by
  let c : Cone ((Functor.const Iᵒᵖ).obj A) := ⟨A, 𝟙 _⟩
  have he : SiteTower.const I (OverSite P Z A) = (ofCone P Z c).tower :=
    (ofCone P Z c).tower.copyMaps_eq (fun _ => Geom.id _) (fun _ => Geom.id _)
      (fun _ => (OverSite.map_id ..).symm) (fun _ => (OverSite.map_id ..).symm)
  rw [he]
  apply coherent_of_cone (fun _ => dense) dense compact
  · intro i U W u w f _ hw h
    exact ⟨i, le_rfl, W, w, 𝟙 _, f, hw,
      show IsPullback (𝟙 _) w w (𝟙 _) from
        IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩,
      h, Category.id_comp _⟩
  · intro i U hu n V hv f h
    exact ⟨i, le_rfl, h⟩

end OverTower

end OAI.NumberTheory.Transcendence
