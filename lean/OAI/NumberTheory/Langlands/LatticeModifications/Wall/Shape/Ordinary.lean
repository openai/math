module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Atlas
public import OAI.NumberTheory.Langlands.AG.Gr.Basic
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal

/-!
# Ordinary matrix atlas at the special fiber

`table`: matrix atlas using ordinary Witt digits.
`castle`: ordinary reframing group. `permit` for its perfection via onCore.
`dance`: action.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

variable {R : Roster} (S : Shape R) (l : ℕ∞)
    {A B C : R.Alg}

def table : Space R.k where
  obj A := S.Matrices (JetRing R.p l A)
  map f := Matrices.map (JetRing.map f.hom.toRingHom)
  map_id {T} _ := by
    rw [show (𝟙 T : T ⟶ T).hom.toRingHom = .id _ from rfl, JetRing.map_id]; rfl
  map_comp f g _ :=
    congrArg (fun z => Matrices.map z _) (JetRing.map_comp f.hom.toRingHom g.hom.toRingHom)

def page : S.atlas l ⟶ S.table l := (S.table l).coreProj R.p

instance atlas_isPerfect : IsPerfect R.p (S.atlas l) :=
  inferInstanceAs (IsPerfect R.p ((S.table l).onCore R.p))

def script : S.atlas l ⟶ (S.table l).perfection R.p :=
  perfection.homLift R.p ((S.table l).coreProj R.p)

@[reassoc (attr := simp)] lemma script_proj :
    S.script l ≫ perfection.proj R.p _ = S.page l := rfl

def tableLower {l m : ℕ∞} (h : m ≤ l) :
    S.table l ⟶ S.table m where
  app := Matrices.map (JetRing.lower h)
  naturality f x := congrArg (fun z => Matrices.map z x)
    (show (JetRing.lower h).comp (JetRing.map f.hom.toRingHom) =
      (JetRing.map f.hom.toRingHom).comp (JetRing.lower h)
      from RingHom.ext fun _ => JetRing.lower_map ..)

@[reassoc] lemma page_tableLower {l m : ℕ∞} (h : m ≤ l) :
    S.page l ≫ S.tableLower h = S.forget h ≫ S.page m :=
  Space.hom_ext fun _ x => (S.tableLower h).naturality _ x

def tagsOrd (q : S.Panel → A) : S.Panel → JetRing R.p l A :=
  fun i => JetRing.of (R.p - WittVector.teichmuller R.p (q i))

def fitsOrd (q : S.Panel → A) : Subgroup (S.Changes (JetRing R.p l A)) where
  carrier := {a | a.Fit (S.tagsOrd l q)}
  mul_mem' := fun ha hb => Changes.Fit.mul ha hb
  one_mem' := Changes.fit_one _
  inv_mem' := fun ha => Changes.Fit.inv ha

lemma tagsOrd_map (q : S.Panel → A) (q' : S.Panel → B) (f : A ⟶ B)
    (h : ∀ i, f.hom (q i) = q' i) (i) :
    JetRing.map f.hom.toRingHom (S.tagsOrd l q i) = S.tagsOrd l q' i := by
  simp [tagsOrd,h]

def castMap {q : S.Panel → A} {q' : S.Panel → B} (f : A ⟶ B)
    (h : ∀ i, f.hom (q i) = q' i) :
    S.fitsOrd l q →* S.fitsOrd l q' :=
  ((Changes.map (JetRing.map f.hom.toRingHom)).comp (Subgroup.subtype _)).codRestrict _
    fun a => Changes.Fit.map a.property _ (S.tagsOrd_map l _ _ f h)

lemma castMap_id {q : S.Panel → A} (a : S.fitsOrd l q) :
    S.castMap l (q' := q) (𝟙 A) (fun _ => rfl) a = a := by
  apply Subtype.ext
  change Changes.map (JetRing.map (.id _)) a.val = _
  rw [JetRing.map_id]
  rfl

lemma castMap_comp {q : S.Panel → A} {q' : S.Panel → B} {q'' : S.Panel → C}
    (f : A ⟶ B) (g : B ⟶ C)
    (h : ∀ i, f.hom (q i) = q' i) (k : ∀ i, g.hom (q' i) = q'' i)
    (a : S.fitsOrd l q) :
    S.castMap l (q' := q'') (f ≫ g)
      (fun i => (congrArg g.hom (h i)).trans (k i)) a =
      S.castMap l g k (S.castMap l f h a) :=
  Subtype.ext (congrArg (fun z => Changes.map z a.val)
    (JetRing.map_comp f.hom.toRingHom g.hom.toRingHom))

def twistOrd (R : Roster) (l : ℕ∞) (A : R.Alg) :
    Gauge R.n R.E (JetRing R.p l A) →* Gauge R.n R.E (JetRing R.p l A) :=
  Gauge.shiftMap R.σ (JetRing.map (pfrob A R.p))

variable {q : S.Panel → A}

def castAct (a : S.fitsOrd l q) (x : S.table l A) : S.table l A :=
  Changes.Fit.act (twistOrd ..) a.property x

lemma castAct_one (q : S.Panel → A) (x : S.table l A) : S.castAct l (q := q) 1 x = x :=
  Changes.Fit.act_one ..

lemma castAct_mul (a b : S.fitsOrd l q) (x : S.table l A) :
    S.castAct l (a * b) x = S.castAct l a (S.castAct l b x) :=
  Changes.Fit.act_mul _ a.property b.property x

lemma castAct_natural {q' : S.Panel → B} (f : A ⟶ B) (h : ∀ i, f.hom (q i) = q' i)
    (a : S.fitsOrd l q) (x : S.table l A) :
    (S.table l).map f (S.castAct l a x) =
      S.castAct l (S.castMap l f h a) ((S.table l).map f x) := by
  refine Changes.Fit.map_act _ a.property x _ (S.tagsOrd_map l _ _ f h) _ (fun g => ?_)
  refine congrArg (fun z => Gauge.shiftMap R.σ z g)
    (show (JetRing.map f.hom.toRingHom).comp (JetRing.map (pfrob A R.p)) =
      (JetRing.map (pfrob B R.p)).comp (JetRing.map f.hom.toRingHom) from ?_)
  rw [← JetRing.map_comp, ← JetRing.map_comp]
  exact congrArg _ (RingHom.ext fun y => map_pow f.hom y _)

/-- Ordinary reframing group at zero input. -/
def castle : Space R.k where
  obj A := S.fitsOrd l (A := A) 0
  map f := S.castMap l f (fun _ => map_zero f.hom)
  map_id _ := S.castMap_id l _
  map_comp f g _ := S.castMap_comp l f g _ _ _

instance : Gr (S.castle l) where
  group A := inferInstanceAs (Group (S.fitsOrd l (A := A) 0))
  base_mul f _ _ := map_mul (S.castMap l f _) _ _

def dance : Gr.Ac (S.castle l) (S.table l) where
  act := S.castAct l
  one_act := S.castAct_one l 0
  mul_act := S.castAct_mul l
  natural f := S.castAct_natural l f _

def permit := (S.castle l).onCore R.p

instance : Gr (S.permit l) where
  group A := inferInstanceAs (Group (S.castle l (core R.p A)))
  base_mul f x y := Gr.base_mul (G := S.castle l) (core.map R.p f) x y

def stamp : S.permit l ⟶ S.castle l := (S.castle l).coreProj R.p

instance : IsPerfect R.p (S.permit l) :=
  inferInstanceAs (IsPerfect R.p ((S.castle l).onCore R.p))

def wax : S.permit l ⟶ (S.castle l).perfection R.p :=
  perfection.homLift R.p (S.stamp l)

@[reassoc (attr := simp)] lemma wax_proj :
    S.wax l ≫ perfection.proj R.p _ = S.stamp l := rfl

lemma isHom_stamp : Gr.IsHom (S.stamp l) :=
  ⟨fun x y => Gr.base_mul (G := S.castle l) (core.proj R.p _) x y⟩

def patrol : Gr.Ac (S.permit l) (S.atlas l) where
  act g := (S.dance l).act g
  one_act x := (S.dance l).one_act x
  mul_act g h x := (S.dance l).mul_act g h x
  natural f g x := (S.dance l).natural (core.map R.p f) g x

lemma page_patrol (g : S.permit l A) (x : S.atlas l A) :
    (S.page l).app ((S.patrol l).act g x) =
      (S.dance l).act ((S.stamp l).app g) ((S.page l).app x) :=
  (S.dance l).natural (core.proj R.p _) g x

variable {S l} {a : S.Actor l A}

def Actor.Fits.permit (h : a.Fits 0) : S.permit l A := ⟨a,h⟩

lemma permit_fits (g : S.permit l A) : Actor.Fits g.val 0 := g.property

lemma patrol_act (h : a.Fits 0) (x : S.atlas l A) :
    (S.patrol l).act h.permit x = h.act x := rfl

variable (S) {m : ℕ∞}

def castLower (h : m ≤ l) {q : S.Panel → A} : S.fitsOrd l q →* S.fitsOrd m q :=
  ((Changes.map (JetRing.lower h)).comp (Subgroup.subtype _)).codRestrict _
    fun a => Changes.Fit.map a.property _ (fun _ => JetRing.lower_of ..)

lemma castLower_castMap (h : m ≤ l) {q : S.Panel → A} {q' : S.Panel → B}
    (f : A ⟶ B) (k : ∀ i, f.hom (q i) = q' i) (g : S.fitsOrd l q) :
    S.castLower h (S.castMap l f k g) = S.castMap m f k (S.castLower h g) :=
  Subtype.ext (congrArg (fun z => Changes.map z g.val)
    (show (JetRing.lower h).comp (JetRing.map f.hom.toRingHom) =
      (JetRing.map f.hom.toRingHom).comp (JetRing.lower h)
      from RingHom.ext fun _ => JetRing.lower_map ..))

lemma tableLower_castAct (h : m ≤ l) {q : S.Panel → A} (a : S.fitsOrd l q)
    (x : S.table l A) :
    (S.tableLower h).app (S.castAct l a x) =
      S.castAct m (S.castLower h a) ((S.tableLower h).app x) := by
  refine Changes.Fit.map_act _ a.property x _ (fun _ => JetRing.lower_of ..) _ (fun g => ?_)
  exact congrArg (fun z => Gauge.shiftMap R.σ z g)
    (show (JetRing.lower h).comp (JetRing.map (pfrob A R.p)) =
      (JetRing.map (pfrob A R.p)).comp (JetRing.lower h)
      from RingHom.ext fun _ => JetRing.lower_map ..)

def castleLower (h : m ≤ l) : S.castle l ⟶ S.castle m where
  app := S.castLower h
  naturality _ _ := S.castLower_castMap ..

lemma isHom_castleLower (h : m ≤ l) : Gr.IsHom (S.castleLower h) :=
  ⟨fun a b => map_mul (S.castLower h) a b⟩

def permitLower (h : m ≤ l) : S.permit l ⟶ S.permit m :=
  (S.castleLower h).onCore R.p

lemma isHom_permitLower (h : m ≤ l) : Gr.IsHom (S.permitLower h) :=
  ⟨fun a b => map_mul (S.castLower h) a b⟩

@[reassoc] lemma stamp_castleLower (h : m ≤ l) :
    S.stamp l ≫ S.castleLower h = S.permitLower h ≫ S.stamp m :=
  Space.hom_ext fun _ g => (S.castleLower h).naturality _ g

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
