module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Flatten
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda

/-! # Coherent predicates over schemes

We can consider a predicate definable not just over a ring R, but over a
scheme. We test this after pullback to noetherian affines.

They can be composed by coherent connectives; pulled back along morphisms;
and projected along separated morphisms of finite type.

This qualitative theory explains our `AGFrame` axioms and in particular implies
that the kernels, graphs etc. used in the representations are definable. We
prove each scheme has a frame, by the explicit construction from an atlas.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

variable {R S A B ι κ : Type}
variable [CommRing R] [CommRing S] [CommRing A] [CommRing B]

namespace PP

variable {X Y : Scheme.{0}}

/-- Predicate on tuples and scheme points with values in local rings. -/
abbrev SchPred (X : Scheme.{0}) (ι : Type) :=
  ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A], X.pt A → (ι → A) → Prop

/-- Definable over a scheme. -/
def SchDef (p : SchPred X ι) : Prop :=
  ∀ ⦃A : Type⦄ [CommRing A] [IsNoetherianRing A] (x : X.pt A),
    Definable (fun _ _ _ φ a => p (x.map φ) a)

namespace SchDef

variable {p q : SchPred X ι}

lemma congr (hp : SchDef p)
    (h : ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] (x : X.pt A) a, p x a ↔ q x a) :
    SchDef q :=
  fun _ _ _ x => (hp x).congr fun _ _ _ _ _ => h _ _

lemma top : SchDef (X := X) (ι := ι) (fun _ _ _ _ _ => True) :=
  fun _ _ _ _ => .top

lemma and (hp : SchDef p) (hq : SchDef q) :
    SchDef (fun _ _ _ x a => p x a ∧ q x a) :=
  fun _ _ _ x => (hp x).and (hq x)

lemma any {I : Type*} [Finite I] {p : I → SchPred X ι} (hp : ∀ i, SchDef (p i)) :
    SchDef (fun _ _ _ x a => ∃ i, p i x a) :=
  fun _ _ _ x => .any (fun i => hp i x)

lemma all {I : Type*} [Finite I] {p : I → SchPred X ι} (hp : ∀ i, SchDef (p i)) :
    SchDef (fun _ _ _ x a => ∀ i, p i x a) :=
  fun _ _ _ x => .all (fun i => hp i x)

lemma reindex (hp : SchDef p) (i : ι → κ) :
    SchDef (fun _ _ _ x a => p x (a ∘ i)) :=
  fun _ _ _ x => (hp x).reindex i

lemma proj [Finite κ] {p : SchPred X (ι ⊕ κ)} (hp : SchDef p) :
    SchDef (fun _ _ _ x a => ∃ b, p x (Sum.elim a b)) :=
  fun _ _ _ x => (hp x).proj

lemma pull (hp : SchDef p) (f : Y ⟶ X) :
    SchDef (fun _ _ _ y a => p (f.pt y) a) := by
  intro _ _ _ y
  simp only [Scheme.pt.pt_map]
  exact hp _

lemma of_Definable {p : Pred R ι} (hp : Definable p) :
    SchDef (fun _ _ _ (x : (Sp R).pt _) a => p x.toRingHom a) := by
  intro _ _ _ x
  simp only [Sp.toRingHom_map]
  exact hp.baseChange _

lemma definable [IsNoetherianRing R] {p : SchPred (Sp R) ι} (hp : SchDef p) :
    Definable (fun _ _ _ ρ a => p (Sp.pt ρ) a) :=
  (hp (Sp.pt (RingHom.id _))).congr fun _ _ _ _ _ => by simp

section
variable [IsNoetherianRing R]

/-- Existential projection along an affine presentation. -/
lemma exAP {P : AP R} {p : SchPred P.obj.X ι} (hp : SchDef p) :
    Definable (fun _ _ _ ρ a => ∃ x, P.obj.π.pt x = Sp.pt ρ ∧ p x a) := by
  have h : Definable (fun _ _ _ σ a => p (Sp.pt σ) a) := definable hp
  refine (h.push_exists (.taut P)).congr ?_
  intro _ _ _ ρ a
  constructor
  · rintro ⟨_, rfl, h⟩
    exact ⟨_, by simp [AP.obj_π], h⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨x.toRingHom, ?_, by simpa using h⟩
    rw [AP.obj_π, Sp.map_pt] at hx
    exact Sp.ptEquiv.symm.injective hx

/-- Existential projection along a morphism with affine target. -/
lemma exSch (X : SchFT R) {p : SchPred X.X ι} (hp : SchDef p) :
    Definable (fun _ _ _ ρ a => ∃ x, X.π.pt x = Sp.pt ρ ∧ p x a) := by
  obtain ⟨d⟩ := (inferInstance : Nonempty (AGAtlas X))
  refine (Definable.any fun i => (hp.pull (d.chart i).f.hom).exAP).congr ?_
  intro _ _ _ ρ a
  constructor
  · rintro ⟨_, _, h, g⟩
    exact ⟨_, by simpa, g⟩
  · rintro ⟨x, h, g⟩
    obtain ⟨i, y, rfl⟩ := d.cover_pt x
    exact ⟨i, y, by simpa using h, g⟩

end

/-- Existential projection. -/
lemma ex (hp : SchDef p) (f : X ⟶ Y) [IsSFT f] :
    SchDef (fun _ _ _ y a => ∃ x, f.pt x = y ∧ p x a) := by
  intro _ _ _ y
  let Z : SFT Y := ⟨X, f⟩
  let c := Z.cart y.hom
  refine ((hp.pull c.hom).exSch _).congr ?_
  intro _ _ _ ρ a
  constructor
  · rintro ⟨x, h, g⟩
    refine ⟨_, ?_, g⟩
    change Z.π.pt (c.hom.pt x) = _
    rw [← Scheme.pt.pt_comp, c.over, Scheme.pt.pt_comp, h]
    exact Scheme.pt.pt_hom _ _
  · rintro ⟨x, h, g⟩
    rw [← Scheme.pt.pt_hom] at h
    exact ⟨c.pb.ptLift x _ h, c.pb.ptLift_snd .., by simpa⟩

lemma map [IsNoetherianRing R] (X : SchFT R) {p : SchPred X.X ι} (hp : SchDef p)
    [IsLocalRing A] [IsLocalRing B] {x : X.X.pt A} {a} (h : p x a) (φ : A →+* B) :
    p (x.map φ) (φ ∘ a) := by
  obtain ⟨d⟩ := (inferInstance : Nonempty (AGAtlas X))
  obtain ⟨i, y, rfl⟩ := d.cover_pt x
  have h' := (definable (hp.pull (d.chart i).f.hom)).map
    (ρ := y.toRingHom) (a := a) (by simpa using h) φ
  rw [← Scheme.pt.pt_map]
  simpa only [← Sp.toRingHom_map, Sp.pt_toRingHom] using h'

end SchDef

end PP

open PP

namespace AGFrame

lemma schDef_names (X : SchFT R) [AGFrame X] :
    SchDef (fun _ _ _ x a => names (X := X) a x) :=
  fun _ _ _ x => AGFrame.definable x

variable [IsNoetherianRing R]
variable {X : SchFT R} [AGFrame X]

lemma names_map [IsLocalRing A] [IsLocalRing B]
    {a} {x : X.X.pt A} (h : names a x) (φ : A →+* B) :
    names (φ ∘ a) (x.map φ) :=
  (schDef_names X).map X h φ

lemma definable_mapGraph (X : SchFT R) [AGFrame X]
    (Y : SchFT S) [AGFrame Y] (f : X.X ⟶ Y.X) :
    Definable (mapGraph X Y f) :=
  (((schDef_names X).reindex Sum.inl).and
    (((schDef_names Y).pull f).reindex Sum.inr)).exSch X

lemma definable_graph {Y : SchFT R} [AGFrame Y] (f : X ⟶ Y) :
    Definable (graph f) :=
  definable_mapGraph X Y f.hom

lemma definable_ker (X : SchFT R) [AGFrame X] :
    Definable (ker X) :=
  definable_graph _

end AGFrame

/-! ## Frame from an atlas -/

namespace AGAtlas

variable {X : SchFT R} (d : AGAtlas X)

def width : ℕ := Finset.univ.sup fun i => (d.chart i).P.n

def slot (i : Fin d.n) : Fin (d.chart i).P.n → Fin d.width :=
  Fin.castLE (Finset.le_sup (f := fun j => (d.chart j).P.n) (Finset.mem_univ i))

lemma slot_injective (i) : Function.Injective (d.slot i) :=
  Fin.castLE_injective _

def tag (a : Fin (d.n + d.width) → A) (i : Fin d.n) : Prop :=
  ∀ j : Fin d.n, a (Fin.castAdd _ j) = if i = j then 1 else 0

lemma tag_unique [Nontrivial A] {a : Fin (d.n + d.width) → A} {i j : Fin d.n}
    (h : d.tag a i) (h' : d.tag a j) : i = j := by
  by_contra g
  have := h j
  rw [h', ite_eq_right g, ite_eq_left rfl] at this
  exact one_ne_zero this

def index (i : Fin d.n) := Fin.natAdd d.n ∘ d.slot i

lemma exists_name_tuple (i : Fin d.n) (x : Fin (d.chart i).P.n → A) :
    ∃ a, d.tag a i ∧ a ∘ d.index i = x := by
  refine ⟨Fin.append (fun j => if i = j then 1 else 0) (Function.extend (d.slot i) x 0), ?_, ?_⟩
  · simp [tag]
  · rw [index, ← Function.comp_assoc, append_comp_right]
    exact funext ((d.slot_injective i).extend_apply _ _)

lemma schDef_tag (i) :
    SchDef (X := X.X) (fun _ _ _ _ a => d.tag a i) := by
  intro A _ _ x
  refine ((Definable.vars_eq_const (R := A) (fun j => if i = j then 1 else 0)).reindex
    (Fin.castAdd d.width)).congr ?_
  intro _ _ _ ρ a
  simp [tag, funext_iff, apply_ite ρ]

open AGFrame

/-- Frame via an atlas. First part of the tuple tags the chart by a unit
vector. Second part gives coordinates in that chart, followed by arbitrary
padding. -/
@[implicit_reducible] def frame : AGFrame X where
  arity := d.n + d.width
  names _ _ _ a x :=
    ∃ i, d.tag a i ∧ ∃ y, (d.chart i).f.hom.pt y = x ∧ names (a ∘ d.index i) y
  unique := by
    rintro _ _ _ a _ _ h ⟨i, hi, y, rfl, hy⟩ ⟨j, hj, z, rfl, hz⟩
    obtain rfl := d.tag_unique hi hj
    rw [AGFrame.unique (by simpa using h) hy hz]
  exists_name _ _ _ x := by
    obtain ⟨i, y, rfl⟩ := d.cover_pt x
    obtain ⟨b, h⟩ := AGFrame.exists_name y
    obtain ⟨a, ha, rfl⟩ := d.exists_name_tuple i b
    exact ⟨a, i, ha, y, rfl, h⟩
  definable _ _ _ x :=
    (SchDef.any fun i => (d.schDef_tag i).and
      (((schDef_names _).reindex (d.index i)).ex (d.chart i).f.hom)) x

variable {Y : SchFT R} (d' : AGAtlas Y)

/-- Equations describing a morphism, from chart i to chart j.
For the identity morphism, this is the overlap. -/
def onCharts (f : X ⟶ Y) (i j) :
    Pred R (Fin (d.chart i).P.n ⊕ Fin (d'.chart j).P.n) :=
  fun _ _ _ ρ a =>
    ∃ x y,
      (d.chart i).P.obj.π.pt x = Sp.pt ρ ∧
      f.hom.pt ((d.chart i).f.hom.pt x) = (d'.chart j).f.hom.pt y ∧
      a ∘ Sum.inl = (d.chart i).P.atPt x ∧
      a ∘ Sum.inr = (d'.chart j).P.atPt y

/-- Translation between graph data and ordinary atlas data:
take disjunction over all chart pairs; check the chart tags and
apply `onCharts` on the corresponding coordinate subtuples. -/
lemma graph_iff [IsLocalRing A] (f : X ⟶ Y) (ρ : R →+* A) (a) :
    @graph _ _ _ _ d.frame d'.frame f _ _ _ ρ a ↔
      ∃ i j,
        d.tag (a ∘ Sum.inl) i ∧
        d'.tag (a ∘ Sum.inr) j ∧
        d.onCharts d' f i j ρ (a ∘ Sum.map (d.index i) (d'.index j)) := by
  constructor
  · rintro ⟨_, h, ⟨i, hi, x, rfl, hx⟩, j, hj, y, e, hy⟩
    exact ⟨i, j, hi, hj, x, y, by simpa using h, e.symm, hx, hy⟩
  · rintro ⟨i, j, hi, hj, x, y, h, e, hx, hy⟩
    exact ⟨_, by simpa, ⟨i, hi, x, rfl, hx⟩, j, hj, y, e.symm, hy⟩

end AGAtlas

variable [IsNoetherianRing R]

instance (X : SchFT R) : Nonempty (AGFrame X) :=
  (inferInstance : Nonempty (AGAtlas X)).map AGAtlas.frame

lemma DSch.surj (X : SchFT R) : ∃ Y : DSch R, Y.obj = X := by
  obtain ⟨fr⟩ := (inferInstance : Nonempty (AGFrame X))
  exact ⟨display X, rfl⟩

end OAI.NumberTheory.Transcendence.Effective
