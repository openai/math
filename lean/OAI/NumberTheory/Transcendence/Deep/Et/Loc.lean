module

public import OAI.NumberTheory.Transcendence.Deep.Et.Strict
public import OAI.NumberTheory.Transcendence.Deep.Et.Basis
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Strict localization at a geometric point

For `x : X.GeomPt`:

* `x.O` is a strictly henselian ring, with local map
  `x.val : x.O →+* x.Ω`.
* `x.locMap : x.loc ⟶ X` is the structure morphism, where
  `x.loc` is an abbreviation for `Sp x.O`.
* `x.locPt : x.loc.GeomPt` is the canonical lift of x
  (see also `x.locLift`).
* `x.mapLoc f : x.loc ⟶ (x.push f).loc` for scheme maps f;
  an isomorphism if f is étale.
* `t.span : x.loc ⟶ Y` extends any lift t of x along an
  étale morphism `Y ⟶ X`.

See `factor_loc` and `loc_ext` for the universal property
of the strict localization; see also `cone_exists` and
`proj_ext` (limit of the neighborhood tower).
-/

noncomputable section
open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.OverPoint

variable {X Y Z : Scheme.{0}} (x : X.GeomPt)

@[expose] public section

abbrev Idx := x.basis.Idx
abbrev stage (i : x.Idx) : X.EtChart := .of (x.basis.map i)

def stageMap (i j : x.Idx) (h : i ≤ j) : x.basis.ring i →+* x.basis.ring j :=
  Sp.pre (x.basis.trans h)

@[simp] lemma spMap_stageMap {i j : x.Idx} (h : i ≤ j) :
    Sp.map (x.stageMap i j h) = x.basis.trans h := Sp.map_pre _

lemma stageMap_id (i : x.Idx) :
    x.stageMap i i le_rfl = RingHom.id _ :=
  spMap_inj (by simp)

lemma stageMap_comp {i j k : x.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    (x.stageMap _ _ h₂).comp (x.stageMap _ _ h₁) = x.stageMap _ _ (h₁.trans h₂) :=
  spMap_inj (by simp [Sp.map_comp])

end

private instance : DirectedSystem x.basis.ring (fun _ _ h => x.stageMap _ _ h) where
  map_self := fun _ => DFunLike.congr_fun (x.stageMap_id _)
  map_map _ _ _ h₁ h₂ := DFunLike.congr_fun (x.stageMap_comp h₁ h₂)

public def locRing : CommRingCat.{0} := CommRingCat.of (DirectLimit x.basis.ring x.stageMap)

@[expose] public section

def O : Type := x.locRing

instance : CommRing x.O := inferInstanceAs (CommRing x.locRing)

abbrev loc := Sp x.O

end

public def ofStage (i : x.Idx) : x.basis.ring i →+* x.O :=
  DirectLimit.Ring.of _ x.stageMap i

@[expose] public section

@[simp] lemma ofStage_stageMap {i j : x.Idx} (h : i ≤ j) (a : x.basis.ring i) :
    x.ofStage j (x.stageMap _ _ h a) = x.ofStage i a :=
  (DirectLimit.eq_of_le (f := x.stageMap) ⟨i, a⟩ j h).symm

lemma exists_ofStage (a : x.O) : ∃ i, ∃ b, x.ofStage i b = a := by
  refine DirectLimit.induction x.stageMap ?_ a
  exact fun i b => ⟨i, b, rfl⟩

lemma ofStage_eq {i : x.Idx} {a b : x.basis.ring i}
    (h : x.ofStage i a = x.ofStage i b) :
    ∃ j, ∃ e : i ≤ j, x.stageMap _ _ e a = x.stageMap _ _ e b := by
  obtain ⟨j, e, _, h⟩ := Quotient.exact h
  exact ⟨j, e, h⟩

lemma desc_exists {R : Type*} [CommRing R]
    (f : ∀ i, x.basis.ring i →+* R)
    (h : ∀ i j (e : i ≤ j) a, f j (x.stageMap _ _ e a) = f i a) :
    ∃ g : x.O →+* R, ∀ i a, g (x.ofStage i a) = f i a :=
  ⟨DirectLimit.Ring.lift _ _ _ f h, DirectLimit.Ring.lift_of _ f h⟩

def proj (i : x.Idx) : x.loc ⟶ Sp (x.basis.ring i) :=
  Sp.map (x.ofStage i)

@[reassoc (attr := simp)]
lemma proj_trans {i j : x.Idx} (h : i ≤ j) :
    x.proj j ≫ x.basis.trans h = x.proj i := by
  rw [← x.spMap_stageMap]
  unfold proj
  rw [← Sp.map_comp]
  exact congrArg _ (RingHom.ext (x.ofStage_stageMap h))

lemma cone_exists (p : ∀ i, Y ⟶ Sp (x.basis.ring i))
    (h : ∀ i j (e : i ≤ j), p j ≫ x.basis.trans e = p i) :
    ∃ f : Y ⟶ x.loc, ∀ i, f ≫ x.proj i = p i := by
  obtain ⟨f, hf⟩ := x.desc_exists (fun i => Sp.adj (p i)) (by
    intro i j e a
    rw [← Sp.adj_comp_map, x.spMap_stageMap, h])
  refine ⟨Sp.adj.symm f, fun i => Sp.adj.injective (RingHom.ext fun a => ?_)⟩
  rw [proj, Sp.adj_comp_map, Equiv.apply_symm_apply, hf]

lemma proj_ext {f g : Y ⟶ x.loc} (h : ∀ i, f ≫ x.proj i = g ≫ x.proj i) : f = g := by
  refine Sp.adj.injective (RingHom.ext fun a => ?_)
  obtain ⟨i, b, rfl⟩ := x.exists_ofStage a
  unfold proj at h
  rw [← Sp.adj_comp_map, h, Sp.adj_comp_map]

def locMap : x.loc ⟶ X :=
  let i : x.Idx := Classical.ofNonempty
  x.proj i ≫ x.basis.map i

@[reassoc (attr := simp)]
lemma proj_map (i : x.Idx) :
    x.proj i ≫ x.basis.map i = x.locMap := by
  let j : x.Idx := Classical.ofNonempty
  obtain ⟨k, e, e'⟩ := exists_ge_ge i j
  change _ = x.proj j ≫ x.basis.map j
  rw [← x.proj_trans e, Category.assoc, x.basis.trans_map,
    ← x.proj_trans e', Category.assoc, x.basis.trans_map]

lemma val_exists :
    ∃ v : x.O →+* x.Ω, ∀ i, Sp.map v ≫ x.proj i = (x.basis.pt i).hom := by
  obtain ⟨p, hp⟩ := x.cone_exists (fun i => (x.basis.pt i).hom)
    (fun _ _ e => x.basis.pt_trans e)
  exact ⟨Sp.pre p, by simpa⟩

def val : x.O →+* x.Ω := x.val_exists.choose

lemma val_proj (i : x.Idx) : Sp.map x.val ≫ x.proj i = (x.basis.pt i).hom :=
  x.val_exists.choose_spec i

lemma val_locMap : Sp.map x.val ≫ x.locMap = x.hom := by
  rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, x.val_proj, Lift.fac]

def locLift : x.Lift x.locMap := ⟨Sp.map x.val, x.val_locMap⟩

@[implicit_reducible] def locPt : x.loc.GeomPt := x.locLift.up

lemma locPt_hom : x.locPt.hom = Sp.map x.val := rfl

@[simp] lemma push_locPt : x.locPt.push x.locMap = x := x.locLift.push_up

@[reassoc (attr := simp)]
lemma locPt_locMap : x.locPt.hom ≫ x.locMap = x.hom := x.val_locMap

@[reassoc (attr := simp)]
lemma locPt_proj (i : x.Idx) : x.locPt.hom ≫ x.proj i = (x.basis.pt i).hom := x.val_proj i

lemma ofStage_lifting (i : x.Idx) :
    Hensel.EtaleLifting (x.ofStage i) x.val := by
  apply Hensel.EtaleLifting.of_scheme
  intro Y f _ p hp
  change _ = Sp.map x.val ≫ x.proj i at hp
  rw [x.val_proj] at hp
  obtain ⟨j, e, g, h₁, h₂⟩ := x.basis.dominates i f ⟨p, hp⟩
  exact ⟨x.proj j ≫ g, by rw [Category.assoc, h₁, x.proj_trans]; rfl, by
    rw [← Category.assoc, x.val_proj]; exact h₂⟩

private lemma strict_aux : IsLocalHom x.val ∧ StrictHenselian x.O := by
  apply StrictHenselian.of_approx
  intro s hs
  choose i b h using x.exists_ofStage
  obtain ⟨j, hj⟩ := (hs.image i).bddAbove
  refine ⟨_, _, x.ofStage j, x.ofStage_lifting j, fun a ha => ?_⟩
  exact ⟨_, (x.ofStage_stageMap (hj (Set.mem_image_of_mem i ha)) (b a)).trans (h a)⟩

instance : StrictHenselian x.O := x.strict_aux.2
instance : IsLocalHom x.val := x.strict_aux.1

@[simp] lemma center_locPt : x.locPt.center = IsLocalRing.closedPoint x.O :=
  spMap_field_closed x.val _

lemma strict_loc : IsStrictCenter x.locPt.center := by
  rw [x.center_locPt]
  exact isStrictCenter_closedPoint _

end
end OAI.NumberTheory.Transcendence.OverPoint

@[expose] public section
namespace OAI.NumberTheory.Transcendence

variable {X Y Z T : Scheme.{0}} {K : Type} [Field K]

/-- A lifting property enjoyed by étale maps and strict localizations:
unique lifting with respect to any field-valued closed point
of a strictly local scheme. -/
class StrictUniqueLift (f : X ⟶ Y) : Prop where
  existsLift {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : a ≫ f = p ≫ g) :
    ∃ l : T ⟶ X, l ≫ f = g ∧ p ≫ l = a
  homExt {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : u ≫ f = v ≫ f) (e : p ≫ u = p ≫ v) : u = v

namespace StrictUniqueLift

lemma exists_lift (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : a ≫ f = p ≫ g) :
    ∃ l : T ⟶ X, l ≫ f = g ∧ p ≫ l = a := existsLift p h g a w

lemma ext (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : u ≫ f = v ≫ f) (e : p ≫ u = p ≫ v) : u = v := homExt p h w e

instance (f : X ⟶ Y) [Etale f] : StrictUniqueLift f where
  existsLift p h g a w := h.exists_lift f g a p rfl w
  homExt p h _ _ w e := h.hom_ext _ w p ⟨_, rfl⟩ e

instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [StrictUniqueLift f] [StrictUniqueLift g] :
    StrictUniqueLift (f ≫ g) where
  existsLift p h k a w := by
    obtain ⟨b, hb, h'⟩ := exists_lift g p h k (a ≫ f) (by rwa [Category.assoc])
    obtain ⟨l, hl, h''⟩ := exists_lift f p h b a h'.symm
    exact ⟨l, by rw [← Category.assoc, hl, hb], h''⟩
  homExt p h u v w e := by
    apply ext f p h _ e
    apply ext g p h
    · simpa
    · rw [← Category.assoc, ← Category.assoc, e]

lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [StrictUniqueLift g]
    [StrictUniqueLift (f ≫ g)] : StrictUniqueLift f where
  existsLift p h k a w := by
    obtain ⟨l, hl, e⟩ := exists_lift (f ≫ g) p h (k ≫ g) a
      (by rw [← Category.assoc, w, Category.assoc])
    exact ⟨l, ext g p h (by rwa [Category.assoc])
      (by rw [← Category.assoc, e, w]), e⟩
  homExt p h _ _ w e := ext (f ≫ g) p h
    (by rw [← Category.assoc, ← Category.assoc, w]) e

lemma base_change {S : Scheme.{0}} {i : X ⟶ Y} {j : X ⟶ Z}
    {f : Y ⟶ S} {g : Z ⟶ S} (H : IsPullback i j f g) [StrictUniqueLift f] :
    StrictUniqueLift j where
  existsLift p h k a w := by
    obtain ⟨b, hb, e⟩ := exists_lift f p h (k ≫ g) (a ≫ i)
      (by rw [Category.assoc, H.w, ← Category.assoc, w, Category.assoc])
    obtain ⟨l, h₁, h₂⟩ := H.exists_lift b k hb
    exact ⟨l, h₂, H.hom_ext (by rw [Category.assoc, h₁, e])
      (by rw [Category.assoc, h₂, w])⟩
  homExt p h _ _ w e := H.hom_ext (ext f p h
    (by rw [Category.assoc, Category.assoc, H.w, ← Category.assoc, w, Category.assoc])
    (by rw [← Category.assoc, ← Category.assoc, e])) w

end StrictUniqueLift

namespace OverPoint

variable (x : X.GeomPt)

instance : StrictUniqueLift x.locMap where
  existsLift p h g a w := by
    choose u h₁ h₂ using fun i =>
      StrictUniqueLift.exists_lift (x.basis.map i) p h g (a ≫ x.proj i) (by simp [w])
    obtain ⟨l, hl⟩ := x.cone_exists u (by
      intro i j e
      apply StrictUniqueLift.ext (x.basis.map i) p h
      · simp [h₁]
      · rw [← Category.assoc, h₂, Category.assoc, x.proj_trans, h₂])
    exact ⟨l, by rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, hl, h₁],
      x.proj_ext (by simp [hl, h₂])⟩
  homExt p h _ _ w e := x.proj_ext fun i =>
    StrictUniqueLift.ext (x.basis.map i) p h (by simp [w])
      (by rw [← Category.assoc, ← Category.assoc, e])

/-- Universal property of the strict localization (existence). -/
lemma factor_loc (p : Sp K ⟶ T) (h : IsStrictCenter (p default))
    (g : T ⟶ X) (m : Sp K ⟶ Sp x.Ω) (w : m ≫ x.hom = p ≫ g) :
    ∃ l : T ⟶ x.loc, l ≫ x.locMap = g ∧ p ≫ l = m ≫ x.locPt.hom :=
  StrictUniqueLift.exists_lift _ p h g _ (by simp [w])

lemma loc_ext (p : Sp K ⟶ T) (h : IsStrictCenter (p default))
    {u v : T ⟶ x.loc} (w : u ≫ x.locMap = v ≫ x.locMap) (e : p ≫ u = p ≫ v) :
    u = v := StrictUniqueLift.ext _ p h w e

lemma locMap_isIso (h : IsStrictCenter x.center) : IsIso x.locMap := by
  obtain ⟨s, h₁, h₂⟩ := StrictUniqueLift.exists_lift x.locMap x.hom h (𝟙 X)
    x.locPt.hom (by simp)
  refine ⟨s, x.loc_ext x.locPt.hom x.strict_loc (by simp [h₁]) ?_, h₁⟩
  rw [← Category.assoc, x.locPt_locMap, h₂, Category.comp_id]

lemma ext_loc (f : Y ⟶ Z) [StrictUniqueLift f] {u v : x.loc ⟶ Y}
    (w : u ≫ f = v ≫ f) (e : x.locPt.hom ≫ u = x.locPt.hom ≫ v) :
    u = v := StrictUniqueLift.ext _ x.locPt.hom x.strict_loc w e

namespace Lift

variable {x} {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)

lemma span_exists : ∃ l : x.loc ⟶ Y, l ≫ f = x.locMap ∧ x.locPt.hom ≫ l = t.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)

def span : x.loc ⟶ Y := t.span_exists.choose

@[reassoc (attr := simp)] lemma span_fac : t.span ≫ f = x.locMap :=
  t.span_exists.choose_spec.1

@[reassoc (attr := simp)] lemma locPt_span : x.locPt.hom ≫ t.span = t.hom :=
  t.span_exists.choose_spec.2

lemma eq_span (u : x.loc ⟶ Y) (w : u ≫ f = x.locMap)
    (e : x.locPt.hom ≫ u = t.hom) : u = t.span :=
  x.ext_loc f (by rw [w, span_fac]) (by rw [e, locPt_span])

@[reassoc]
lemma span_post (g : Y ⟶ Z) {f' : Z ⟶ X} [StrictUniqueLift f'] (w : g ≫ f' = f) :
    (t.post g w).span = t.span ≫ g := by
  symm
  exact eq_span _ _ (by simp [w]) (by simp)

lemma span_eq_span {t' : x.Lift f} : t.span = t'.span ↔ t = t' :=
  ⟨fun h => Lift.ext (by rw [← t.locPt_span, h, t'.locPt_span]), congrArg _⟩

instance : StrictUniqueLift t.span := by
  have : StrictUniqueLift (t.span ≫ f) := by rw [span_fac]; infer_instance
  exact StrictUniqueLift.of_comp t.span f

end Lift

@[reassoc (attr := simp)]
lemma span_res {U V : X.EtChart} (t : x.Lift U.hom) (i : U ⟶ V) :
    (t.res i).span = t.span ≫ i.left := t.span_post i.left i.w

@[simp] lemma span_proj (i : x.Idx) : (x.basis.pt i).span = x.proj i :=
  (Lift.eq_span _ _ (x.proj_map _) (x.locPt_proj _)).symm

@[simp] lemma span_locLift : x.locLift.span = 𝟙 _ :=
  (Lift.eq_span _ _ (Category.id_comp _) (Category.comp_id _)).symm

variable (f : X ⟶ Y)

lemma mapLoc_exists : ∃ l : x.loc ⟶ (x.push f).loc,
    l ≫ (x.push f).locMap = x.locMap ≫ f ∧
    x.locPt.hom ≫ l = (x.push f).locPt.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)

/-- Functoriality of strict localization. -/
def mapLoc : x.loc ⟶ (x.push f).loc := (x.mapLoc_exists f).choose

@[reassoc (attr := simp)]
lemma mapLoc_locMap :
    x.mapLoc f ≫ (x.push f).locMap = x.locMap ≫ f :=
  (x.mapLoc_exists f).choose_spec.1

@[reassoc (attr := simp)]
lemma locPt_mapLoc :
    x.locPt.hom ≫ x.mapLoc f = (x.push f).locPt.hom :=
  (x.mapLoc_exists f).choose_spec.2

@[simp] lemma push_mapLoc :
    x.locPt.push (x.mapLoc f) = (x.push f).locPt :=
  congrArg (OverPoint.mk _) (x.locPt_mapLoc f)

/-- `mapLoc` with explicit target point. -/
def mapLocTo (y : Y.GeomPt) (h : x.push f = y) : x.loc ⟶ y.loc :=
  h ▸ x.mapLoc f

@[reassoc (attr := simp)]
lemma mapLocTo_locMap (y : Y.GeomPt) (h : x.push f = y) :
    x.mapLocTo f y h ≫ y.locMap = x.locMap ≫ f := by
  subst y; exact mapLoc_locMap ..

@[simp] lemma push_mapLocTo (y : Y.GeomPt) (h : x.push f = y) :
    x.locPt.push (x.mapLocTo f y h) = y.locPt := by
  subst y; exact push_mapLoc ..

lemma mapLocTo_rfl : x.mapLocTo f _ rfl = x.mapLoc f := rfl

@[simp] lemma mapLocTo_id :
    x.mapLocTo (𝟙 _) _ x.push_id = 𝟙 _ :=
  x.ext_loc x.locMap (by simp) ((push_eq_iff ..).mp (by simp))

@[reassoc]
lemma mapLocTo_comp (g : Y ⟶ Z) (y : Y.GeomPt) (z : Z.GeomPt)
    (h : x.push f = y) (k : y.push g = z) :
    x.mapLocTo f y h ≫ y.mapLocTo g z k =
      x.mapLocTo (f ≫ g) z (by rw [push_comp, h, k]) :=
  x.ext_loc z.locMap (by simp)
    ((push_eq_iff ..).mp (by rw [push_comp, push_mapLocTo, push_mapLocTo, push_mapLocTo]))

/-- Definitional boundary variant (only at default transparency);
`mapLocTo_comp` can be easier for rewrites. -/
lemma mapLoc_comp (g : Y ⟶ Z) :
    x.mapLoc (f ≫ g) = x.mapLoc f ≫ (x.push f).mapLoc g :=
  (x.mapLocTo_comp f g _ _ rfl rfl).symm

lemma mapLoc_id : x.mapLoc (𝟙 _) = 𝟙 x.loc := x.mapLocTo_id

@[reassoc]
lemma span_map {i : Z ⟶ T} {u : Z ⟶ X} {v : T ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (w : CommSq i u v f) (t : x.Lift u) :
    x.mapLoc f ≫ (t.map w).span = t.span ≫ i := by
  apply x.ext_loc v
  · rw [Category.assoc, Lift.span_fac, mapLoc_locMap, Category.assoc, w.w,
      Lift.span_fac_assoc]
  · rw [locPt_mapLoc_assoc, Lift.locPt_span, Lift.locPt_span_assoc, Lift.hom_map]

section
variable [StrictUniqueLift f]

@[reassoc (attr := simp)]
lemma mapLoc_span : x.mapLoc f ≫ (x.taut f).span = x.locMap :=
  x.ext_loc f (by simp) (by simp)

instance : IsIso (x.mapLoc f) := by
  obtain ⟨g, h₁, h₂⟩ := StrictUniqueLift.exists_lift x.locMap
    (x.push f).locPt.hom (x.push f).strict_loc (x.taut f).span x.locPt.hom (by simp)
  exact ⟨g,
    x.ext_loc x.locMap (by simp [h₁]) (by simp [h₂]),
    (x.push f).ext_loc (x.push f).locMap (by
      rw [Category.assoc, mapLoc_locMap, ← Category.assoc, h₁, Lift.span_fac,
        Category.id_comp]) (by rw [← Category.assoc, h₂]; simp)⟩

instance (y : Y.GeomPt) (h : x.push f = y) : IsIso (x.mapLocTo f y h) := by
  subst y
  rw [mapLocTo_rfl]
  infer_instance

end

variable {x f}

namespace Lift

variable {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)

/-- Strict localization upstairs to downstairs. -/
abbrev down : t.up.loc ⟶ x.loc := t.up.mapLocTo f x t.push_up

@[reassoc (attr := simp)]
lemma down_span : t.down ≫ t.span = t.up.locMap := by
  induction x, t using Lift.induction with
  | taut y => exact y.mapLoc_span f

omit [StrictUniqueLift f] in
@[reassoc (attr := simp)]
lemma locPt_down : t.up.locPt.hom ≫ t.down = x.locPt.hom := by
  induction x, t using Lift.induction with
  | taut y => exact y.locPt_mapLoc f

end Lift

variable (x f)

def mapO : (x.push f).O →+* x.O := Sp.pre (x.mapLoc f)

@[simp] lemma spMap_mapO : Sp.map (x.mapO f) = x.mapLoc f := Sp.map_pre _

@[simp] lemma val_mapO (a : (x.push f).O) :
    x.val (x.mapO f a) = (x.push f).val a :=
  DFunLike.congr_fun (show x.val.comp (x.mapO f) = (x.push f).val from
    spMap_inj (by rw [Sp.map_comp, spMap_mapO]; exact x.locPt_mapLoc f)) a

instance : IsLocalHom (x.mapO f) where
  map_nonunit a h := IsUnit.of_map (x.push f).val _ (by rw [← x.val_mapO]; exact h.map _)

lemma mapO_id : x.mapO (𝟙 X) = RingHom.id x.O :=
  spMap_inj ((x.spMap_mapO _).trans ((x.mapLoc_id).trans Sp.map_id.symm))

lemma mapO_comp (g : Y ⟶ Z) :
    x.mapO (f ≫ g) = (x.mapO f).comp ((x.push f).mapO g) := by
  have h : Sp.map ((x.mapO f).comp ((x.push f).mapO g)) =
      x.mapLoc f ≫ (x.push f).mapLoc g := by
    rw [Sp.map_comp, spMap_mapO, spMap_mapO]
  exact spMap_inj ((x.spMap_mapO (f ≫ g)).trans ((x.mapLoc_comp f g).trans h.symm))

lemma bijective_pre {A B : Type} [CommRing A] [CommRing B] (g : Sp B ⟶ Sp A)
    [IsIso g] : Function.Bijective (Sp.pre g) := by
  have l : (Sp.pre (inv g)).comp (Sp.pre g) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  have r : (Sp.pre g).comp (Sp.pre (inv g)) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  exact ⟨Function.LeftInverse.injective (g := Sp.pre (inv g)) (DFunLike.congr_fun l),
    fun b => ⟨_, DFunLike.congr_fun r b⟩⟩

lemma bijective_mapO [StrictUniqueLift f] : Function.Bijective (x.mapO f) :=
  bijective_pre _

/-- Canonical point with values in the strict localization. -/
def locPoint : X.pt x.O := ⟨x.locMap⟩

@[simp]
lemma support_locPoint : x.locPoint.support = x.center := by
  change x.locMap (IsLocalRing.closedPoint x.O) = _
  rw [← x.center_locPt]
  exact congrArg center x.push_locPt

lemma locPoint_mapO :
    (x.push f).locPoint.map (x.mapO f) = f.pt x.locPoint :=
  Scheme.pt.ext (by rw [Scheme.pt.hom_map, spMap_mapO]; exact x.mapLoc_locMap f)

/-- Map from the local ring. -/
def ofOs : X.Os x.center →+* x.O :=
  x.locPoint.evalOs' _ x.support_locPoint

instance : IsLocalHom x.ofOs := by unfold ofOs; infer_instance

lemma ptOs_ofOs : (X.ptOs x.center).map x.ofOs = x.locPoint :=
  Scheme.pt.ptOs_map_evalOs' ..

lemma ofOs_naturality :
    (x.mapO f).comp (x.push f).ofOs = x.ofOs.comp (f.mapOs' x.center (x.push f).center rfl) := by
  apply Scheme.ptOs_map_injective (x.push f).center
  rw [← Scheme.pt.map_map, ptOs_ofOs, locPoint_mapO]
  rw [← x.ptOs_ofOs, Scheme.pt.pt_map, Scheme.pt_ptOs, Scheme.pt.map_map]
  rfl

/-- Germ of a global section. -/
def germ : Γ(X, ⊤) →+* x.O := x.locPoint.evalΓ

lemma germ_def (s : Γ(X, ⊤)) : x.germ s = Sp.global.symm (x.locMap.appTop s) := rfl

lemma ofOs_germOs_top (s : Γ(X, ⊤)) :
    x.ofOs (X.germOs ⊤ _ trivial s) = x.germ s :=
  Scheme.pt.evalOs'_germOs_top ..

lemma germ_naturality (s : Γ(Y, ⊤)) :
    x.mapO f ((x.push f).germ s) = x.germ (f.appTop s) := by
  rw [germ, ← Scheme.pt.evalΓ_map, locPoint_mapO]
  rfl

lemma val_locPoint : x.locPoint.map x.val = x.pt := Scheme.pt.ext x.val_locMap

lemma val_germ (s : Γ(X, ⊤)) : x.val (x.germ s) = x.pt.evalΓ s := by
  rw [germ, ← Scheme.pt.evalΓ_map, val_locPoint]

lemma germ_isUnit (s : Γ(X, ⊤)) :
    IsUnit (x.germ s) ↔ x.center ∈ X.basicOpen s := by
  rw [← x.support_locPoint, Scheme.pt.support_basicOpen_iff_evalΓ, germ]

end OverPoint
end OAI.NumberTheory.Transcendence
