module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Patch

/-! # Spreading sparse patches

Suppose two cloths on a graph representation `X` agree along a resolving
map, and both cloths extend in the source component additively to morphisms
between objects of `X`. To get agreement everywhere, it suffices that each
vertex connects to a vertex in the image by a zigzag of edges that:
* are isos under `X`
* carry isos of rows (eventually) through their source maps.

Indeed conjugation along the zigzag works: only naturality at the source
is needed to check the patch, so naturality reduces to the span condition.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cloth
open _root_.CategoryTheory Limits Filter DG

variable {M : Type} {Z : DGCat.{0}} {G J : Graph} {T : Type} [SmallCategory T]
variable {C : Type} [SmallCategory C] [Preadditive C]

structure Root (d : Cloth G T M Z) (X : G.Rep C) where
  map {i j} (f : X.obj i ⟶ X.obj j) (x) : (d.row i x).src ⟶ (d.row j x).src
  wire {i j} (e : G.edge i j) (x) : map (X.map e) x = d.wire e x
  thread {i j} (f : X.obj i ⟶ X.obj j) {x y} (h : x ⟶ y) :
    d.thread i h ≫ map f y = map f x ≫ d.thread j h

  id i x : map (𝟙 (X.obj i)) x = 𝟙 _
  comp {i j k} (f : X.obj i ⟶ X.obj j) (g : X.obj j ⟶ X.obj k) x :
    map (f ≫ g) x = map f x ≫ map g x
  add {i j} (f g : X.obj i ⟶ X.obj j) x :
    map (f + g) x = map f x + map g x

variable {a b : Cloth G T M Z} {l : Filter T} {X : G.Rep C}

namespace Root
variable (r : a.Root X)

lemma zero (i j : G.Obj) x : r.map (0 : X.obj i ⟶ X.obj j) x = 0 := by
  simpa only [add_zero, left_eq_add] using r.add (0 : X.obj i ⟶ X.obj j) 0 x

lemma neg {i j} (f : X.obj i ⟶ X.obj j) x : r.map (-f) x = -r.map f x := by
  rw [eq_neg_iff_add_eq_zero, ← r.add, neg_add_cancel, r.zero]

def mapIso {i j} (e : X.obj i ≅ X.obj j) x : (a.row i x).src ≅ (a.row j x).src where
  hom := r.map e.hom x
  inv := r.map e.inv x
  hom_inv_id := by rw [← r.comp, e.hom_inv_id, r.id]
  inv_hom_id := by rw [← r.comp, e.inv_hom_id, r.id]

include r in
lemma wire_iso {i j} (e : G.edge i j) (h : IsIso (X.map e)) x :
    IsIso (a.wire e x) := by
  rw [← r.wire]
  exact (r.mapIso (asIso (X.map e)) x).isIso_hom

end Root


abbrev Root.pre (r : a.Root X) (u : J.Map G) : (a.pre u).Root (X.pre u) where
  map := r.map
  wire e := r.wire (u.map e)
  thread := r.thread
  id i := r.id (u.obj i)
  comp := r.comp
  add := r.add

lemma Patch.span (d : a.Patch b l) (r : a.Root X) (s : b.Root X)
    {i j} {f : X.obj i ⟶ X.obj j} (h : X.Span f) :
    ∀ᶠ x in l, ∀ hi hj,
      r.map f x ≫ (d.iso j x hj).hom.src = (d.iso i x hi).hom.src ≫ s.map f x := by
  induction h with
  | edge e => simpa only [Root.wire] using d.wire e
  | id => exact Eventually.of_forall fun _ _ _ => by rw [r.id, s.id, Category.id_comp, Category.comp_id]

  | zero => exact Eventually.of_forall fun _ _ _ => by rw [r.zero, s.zero, zero_comp, comp_zero]
  | add _ _ p q =>
    filter_upwards [p, q] with x a b hi hj
    rw [r.add, s.add, Preadditive.add_comp, a hi hj, b hi hj, Preadditive.comp_add]
  | neg _ p =>
    filter_upwards [p] with x a hi hj
    rw [r.neg, s.neg, Preadditive.neg_comp, a hi hj, Preadditive.comp_neg]
  | @comp v w z f g _ _ p q =>
    filter_upwards [p, q, d.high w] with x a b hw hi hj
    rw [r.comp, s.comp, Category.assoc, b hw hj, ← Category.assoc, a hi hw, Category.assoc]
  | inv e _ p =>
    filter_upwards [p] with x a hi hj
    exact (r.mapIso e x).inv_comp_eq.mpr (((s.mapIso e x).comp_inv_eq.mpr
      (a hj hi)).symm.trans (Category.assoc ..))


def Root.Travel (r : a.Root X) (l : Filter T) {i j} (e : X.obj i ≅ X.obj j) : Prop :=
  ∀ᶠ x in l, (a.row i x).Visa (a.row j x) (r.map e.hom x)

lemma Root.Travel.refl (r : a.Root X) (l : Filter T) (i : G.Obj) :
    r.Travel l (Iso.refl (X.obj i)) := by
  filter_upwards with x
  exact ⟨Iso.refl _, (r.id ..).symm⟩

lemma Root.Travel.symm {r : a.Root X} {i j} {e : X.obj i ≅ X.obj j}
    (h : r.Travel l e) : r.Travel l e.symm :=
  h.mono fun x v => v.inv _ (r.mapIso e x).hom_inv_id

lemma Root.Travel.trans {r : a.Root X} {i j k} {e : X.obj i ≅ X.obj j} {f : X.obj j ≅ X.obj k}
    (h : r.Travel l e) (g : r.Travel l f) : r.Travel l (e ≪≫ f) := by
  filter_upwards [h, g] with x v w
  rw [Iso.trans_hom, r.comp]
  exact v.comp w

attribute [local irreducible] DGCat.instCategoryObj

/-- Given coverage by simultaneous travel. -/
lemma spread_aux (r : a.Root X) (s : b.Root X) (u : J.Map G) (res : X.Resolves u)
    (cover : ∀ i, ∃ j, ∃ e : X.obj i ≅ X.obj (u.obj j),
      X.Span e.hom ∧ r.Travel l e ∧ s.Travel l e)
    (core : (a.pre u).Match (b.pre u) l) :
    a.Match b l := by
  choose j e span br bs using cover
  obtain ⟨p⟩ := core

  refine match_of (fun i => (p.high (j i)).and ((br i).and (bs i).symm))
    (fun i x h => r.map (e i).hom x ≫ (p.iso (j i) x h.1).hom.src ≫ s.map (e i).inv x)
    ?_ ?_ ?_
  · intro i x y f h k
    rw [← Category.assoc, r.thread, Category.assoc, ← Category.assoc (a.thread _ f)]
    erw [p.thread (j i) f h.1 k.1, Category.assoc, s.thread]
    rw [Category.assoc, Category.assoc]
  · intro i k f
    let g := (e i).inv ≫ X.map f ≫ (e k).hom
    have sp : (X.pre u).Span (i := j i) (j := j k) g :=
      res.full ((.inv _ (span i) : X.Span _).comp ((.edge f : X.Span _).comp (span k)))
    filter_upwards [p.span (r.pre u) (s.pre u) sp] with x d hi hk
    have E : r.map g x ≫ (p.iso (j k) x hk.1).hom.src =
        (p.iso (j i) x hi.1).hom.src ≫ s.map g x :=
      d hi.1 hk.1
    have lft : r.map (e i).hom x ≫ r.map g x = a.wire f x ≫ r.map (e k).hom x := by
      rw [← r.comp, (e i).hom_inv_id_assoc, r.comp, r.wire]
    have rgt : s.map g x ≫ s.map (e k).inv x = s.map (e i).inv x ≫ b.wire f x := by
      rw [← s.comp]
      dsimp only [g]

      rw [Category.assoc, Category.assoc, (e k).hom_inv_id, Category.comp_id, s.comp, s.wire]
    rw [← Category.assoc, ← lft, Category.assoc, ← Category.assoc (r.map g x),
      E, Category.assoc, rgt, Category.assoc, Category.assoc]
  · intro i x h
    exact h.2.1.comp ((Row.Visa.comp ⟨_, rfl⟩ h.2.2))


def Holds (d : Cloth G T M Z) (l : Filter T) {i j} (e : G.edge i j) : Prop :=
  ∀ᶠ x in l, (d.row i x).Visa (d.row j x) (d.wire e x)

lemma spread (r : a.Root X) (s : b.Root X) (u : J.Map G) (res : X.Resolves u)
    (P : ∀ {i j}, G.edge i j → Prop)
    (cover : ∀ i, ∃ j, Relation.EqvGen (fun v w => ∃ e : G.edge v w, P e) i (u.obj j))
    (holds : ∀ {i j} (e : G.edge i j), P e → IsIso (X.map e) ∧ a.Holds l e ∧ b.Holds l e)
    (core : (a.pre u).Match (b.pre u) l) :
    a.Match b l := by
  refine spread_aux r s u res ?_ core
  intro i
  obtain ⟨j, q⟩ := cover i
  use j
  generalize u.obj j = k at q ⊢
  induction q with
  | rel _ _ h =>
    obtain ⟨e, he⟩ := h
    obtain ⟨ie, p, q⟩ := holds e he
    exact ⟨asIso (X.map e), .edge e,
      by simpa only [Holds, Root.Travel, asIso_hom, r.wire] using p,
      by simpa only [Holds, Root.Travel, asIso_hom, s.wire] using q⟩
  | refl => exact ⟨Iso.refl _, .id _, .refl .., .refl ..⟩
  | symm _ _ _ h =>
    obtain ⟨e,a,b,c⟩ := h
    exact ⟨_, .inv e a, b.symm, c.symm⟩

  | trans _ _ _ _ _ h p =>
    obtain ⟨e,a,b,c⟩ := h
    obtain ⟨f,x,y,z⟩ := p
    exact ⟨e ≪≫ f, a.comp x, b.trans y, c.trans z⟩

variable {Z' : DGCat.{0}}

def Root.post (r : a.Root X) (F : Z.Obj ⥤ Z'.Obj) [F.Additive] : (a.post F).Root X where
  map f x := F.map (r.map f x)
  wire e x := congrArg F.map (r.wire e x)
  thread f _ _ h := by
    simpa only [F.map_comp] using congrArg F.map (r.thread f h)
  id i x := by rw [r.id, F.map_id]
  comp f g x := by rw [r.comp, F.map_comp]
  add f g x := by rw [r.add, F.map_add]

lemma Holds.post {i j} {e : G.edge i j} (h : a.Holds l e) (F : Z.Obj ⥤ Z'.Obj) :
    (a.post F).Holds l e :=
  h.mono fun _ u => u.map F

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cloth
