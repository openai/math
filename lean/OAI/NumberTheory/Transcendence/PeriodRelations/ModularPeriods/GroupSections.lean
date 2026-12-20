module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGroupObj
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart

/-!
# Sections of a group scheme

`Sec E s` is sections of `E` over arbitrary `s : X ⟶ S`.
Tiny wrapper in additive notation/order and with convenient
operations for our point style. Mathlib section = map to group
object; equivalence `overEquiv` by re-bundling.
Operations:

* `Sec.atPt x e`, `Sec.pull f e`: additive evaluation/restriction,
  where `e` identifies output base point
  (e.g. `Sec.atPt x rfl a`). Also `a.eval x`, `a.restrict f`.
* `Sec.ofPt`, `Sec.toPt`: section over affine ↔ point.
* `Sec.identity` on the group scheme (universal section).
* `HomRel E F h`: like `AGp.Cart h E F` without cartesianness.
  `push`, `pt` additively. `ofHom`, `ofCart`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

open AlgebraicGeometry CategoryTheory

variable {S T X X' : Scheme.{0}}

/-- A section of a group scheme over arbitrary base-test. -/
@[ext]
structure Sec (E : AGp S) (s : X ⟶ S) where
  hom : X ⟶ E.alg.X
  over : hom ≫ E.alg.π = s

namespace Sec

open MonObj

variable {E : AGp S} {s : X ⟶ S}

def overEquiv : Sec E s ≃ Additive (Over.mk s ⟶ E.over) where
  toFun a := Additive.ofMul (Over.homMk _ a.over)
  invFun b := ⟨_,b.toMul.w⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (Sec E s) := overEquiv.addCommGroup

def pushOver : Sec E s ≃+ Additive (Over.mk s ⟶ E.over) where
  __ := overEquiv
  map_add' _ _ := rfl

variable {s' : X' ⟶ S}

/-- Pullback along a map of test objects. -/
def pull (f : X' ⟶ X) (h : f ≫ s = s') : Sec E s →+ Sec E s' :=
  AddMonoidHom.mk'
    (fun a => ⟨f ≫ a.hom, by rw [Category.assoc, a.over, h]⟩)
    fun a b => pushOver.injective <| show _ from congrArg Additive.ofMul <|
      comp_mul (Over.homMk f h : Over.mk s' ⟶ Over.mk s)
        (overEquiv a).toMul (overEquiv b).toMul

@[simp] lemma pull_hom (f : X' ⟶ X) (h : f ≫ s = s') (a : Sec E s) :
    (pull f h a).hom = f ≫ a.hom := rfl

@[simp] lemma pull_id (a : Sec E s) : pull (𝟙 _) (Category.id_comp _) a = a := by
  ext1
  simp

@[simp] lemma pull_pull {X'' : Scheme.{0}} {s'' : X'' ⟶ S} (f : X' ⟶ X) (g : X'' ⟶ X')
    (hf : f ≫ s = s') (hg : g ≫ s' = s'') (a : Sec E s) :
    pull g hg (pull f hf a) = pull (g ≫ f) (by rw [Category.assoc, hf, hg]) a := by
  ext1; simp

abbrev restrict (a : Sec E s) (f : X' ⟶ X) : Sec E (f ≫ s) := pull f rfl a

variable {R : Type} [CommRing R] {q : S.pt R}

/-- Evaluate affine section as algebraic-group point. -/
def toPt : Sec E q.hom ≃+ E.pt q where
  __ := overEquiv.trans ((Additive.ofMul).symm.trans (E.evalOver q))
  map_add' a b := E.evalOver_mul (overEquiv a).toMul (overEquiv b).toMul

@[simp] lemma toPt_val_hom (a : Sec E q.hom) : (a.toPt).val.hom = a.hom := rfl

abbrev ofPt : E.pt q ≃+ Sec E q.hom := toPt.symm

@[simp] lemma ofPt_hom (x : E.pt q) : (ofPt x).hom = x.val.hom := rfl

def atPt (x : X.pt R) (e : s.pt x = q) : Sec E s →+ E.pt q :=
  toPt.toAddMonoidHom.comp (pull x.hom (congrArg Scheme.pt.hom e))

@[simp] lemma atPt_val (x : X.pt R) (e : s.pt x = q) (a : Sec E s) :
    (atPt x e a).val = a.hom.pt x := rfl

abbrev eval (a : Sec E s) (x : X.pt R) : E.pt (s.pt x) := atPt x rfl a

lemma ext_pt {a b : Sec E s}
    (h : ∀ {R : Type} [CommRing R] (x : X.pt R), atPt x rfl a = atPt x rfl b) : a = b :=
  Sec.ext <| Scheme.Hom.ext_pt _ _ fun {_} _ x => congrArg AGp.pt.val (h x)

@[simp] lemma atPt_pull (f : X' ⟶ X) (h : f ≫ s = s') (x : X'.pt R) (e : s'.pt x = q)
    (a : Sec E s) :
    atPt x e (pull f h a) = atPt (f.pt x) (by rw [← Scheme.pt.pt_comp,h,e]) a :=
  AGp.pt.ext (Scheme.pt.pt_comp f _ x)

@[simp] lemma map_atPt {R' : Type} [CommRing R'] {q' : S.pt R'}
    (x : X.pt R) (e : s.pt x = q) (φ : R →+* R') (e' : q.map φ = q') (a : Sec E s) :
    E.map φ e' (atPt x e a) = atPt (x.map φ) (by rw [Scheme.pt.pt_map, e,e']) a :=
  AGp.pt.ext (Scheme.pt.pt_map _ x φ).symm

def identity (E : AGp S) : Sec E E.alg.π := ⟨𝟙 _,Category.id_comp _⟩

@[simp] lemma identity_hom : (identity E).hom = 𝟙 _ := rfl

@[simp] lemma pull_identity (a : Sec E s) :
    pull a.hom a.over (identity E) = a := Sec.ext (Category.comp_id _)

@[simp] lemma atPt_identity (x : E.pt q) :
    atPt x.val x.property (identity E) = x :=
  AGp.pt.ext (Scheme.pt.pt_id x.val)

end Sec

/-- An additive map over a base map. -/
@[ext] structure HomRel (E : AGp S) (F : AGp T) (b : S ⟶ T) where
  hom : E.alg.X ⟶ F.alg.X
  over : hom ≫ F.alg.π = E.alg.π ≫ b
  additive {R : Type} [CommRing R] {q : S.pt R} (x y : E.pt q) :
    let m (z : E.pt q) := F.mkPt (s := b.pt q) (hom.pt z.val)
      (by rw [← Scheme.pt.pt_comp,over,Scheme.pt.pt_comp,z.property])
    m (x+y) = m x + m y

namespace HomRel

variable {E : AGp S} {F : AGp T} {b : S ⟶ T}
variable {R : Type} [CommRing R] {q : S.pt R} {r : T.pt R}
variable (f : HomRel E F b)

def pt (e : b.pt q = r) : E.pt q →+ F.pt r :=
  .mk' (fun z => F.mkPt (f.hom.pt z.val)
    (by rw [← Scheme.pt.pt_comp,f.over,Scheme.pt.pt_comp,z.property,e]))
    (by subst r; exact fun x y => f.additive x y)

@[simp] lemma pt_val (e : b.pt q = r) (z : E.pt q) :
    (f.pt e z).val = f.hom.pt z.val := rfl

@[simp] lemma map_pt {R' : Type} [CommRing R'] {r' : T.pt R'}
    (e : b.pt q = r) (φ : R →+* R') (e' : r.map φ = r') (z : E.pt q) :
    F.map φ e' (f.pt e z) = f.pt (by rw [Scheme.pt.pt_map,e,e']) (E.map φ rfl z) :=
  AGp.pt.ext (Scheme.pt.pt_map ..).symm

variable {s : X ⟶ S} {t : X ⟶ T}

def pushRaw (e : s ≫ b = t) (a : Sec E s) : Sec F t :=
  ⟨a.hom ≫ f.hom, by rw [Category.assoc, f.over, ← Category.assoc, a.over,e]⟩

lemma atPt_pushRaw (e : s ≫ b = t) (x : X.pt R) (h : t.pt x = r) (a : Sec E s) :
    Sec.atPt x h (f.pushRaw e a) =
      f.pt (by rw [← Scheme.pt.pt_comp,e,h]) (Sec.atPt x rfl a) :=
  AGp.pt.ext (Scheme.pt.pt_comp a.hom _ x)

def push (e : s ≫ b = t) : Sec E s →+ Sec F t :=
  .mk' (f.pushRaw e) fun a a' => Sec.ext_pt fun _ => by simp [atPt_pushRaw]

@[simp] lemma push_hom (e : s ≫ b = t) (a : Sec E s) :
    (f.push e a).hom = a.hom ≫ f.hom := rfl

@[simp] lemma atPt_push (e : s ≫ b = t) (x : X.pt R) (h : t.pt x = r) (a : Sec E s) :
    Sec.atPt x h (f.push e a) =
      f.pt (by rw [← Scheme.pt.pt_comp,e,h]) (Sec.atPt x rfl a) :=
  f.atPt_pushRaw e x h a

lemma pull_push (e : s ≫ b = t) (g : X' ⟶ X) {t' : X' ⟶ T} (h : g ≫ t = t') (a : Sec E s) :
    Sec.pull g h (f.push e a) =
      f.push (by rw [Category.assoc,e,h]) (Sec.pull g rfl a) := by
  ext1; simp

/-- Build given pointwise description. -/
def make (g : E.alg.X ⟶ F.alg.X) (over : g ≫ F.alg.π = E.alg.π ≫ b)
    (ρ : ∀ {R : Type} [CommRing R] (q : S.pt R), E.pt q →+ F.pt (b.pt q))
    (on : ∀ {R : Type} [CommRing R] (q : S.pt R) (x), (ρ q x).val = g.pt x.val) :
    HomRel E F b where
  hom := g
  over := over
  additive {R} _ {q} x y := by
    intro m
    have eq z : m z = ρ q z := AGp.pt.ext (on _ _).symm
    rw [eq,eq,eq,map_add]

def ofCart (c : AGp.Cart b E F) : HomRel E F b :=
  make c.alg.hom c.alg.pb.w (fun _ => (c.pt rfl).toAddMonoidHom) (fun _ _ => rfl)

@[simp] lemma ofCart_hom (c : AGp.Cart b E F) : (ofCart c).hom = c.alg.hom := rfl

@[simp] lemma ofCart_pt (c : AGp.Cart b E F) (e : b.pt q = r) (x : E.pt q) :
    (ofCart c).pt e x = c.pt e x := rfl

variable {G : AGp S}

def ofHom (g : E ⟶ G) : HomRel E G (𝟙 S) :=
  make g.alg.hom (by rw [g.alg.over, Category.comp_id])
    (fun q => (G.map _ (q.map_id.trans q.pt_id.symm)).comp (g.pt q))
    (fun _ x => (Scheme.pt.map_id _).trans (AGp.alg_val g x).symm)

@[simp] lemma ofHom_hom (g : E ⟶ G) : (ofHom g).hom = g.alg.hom := rfl

@[simp] lemma ofHom_pt (g : E ⟶ G) (x : E.pt q) :
    (ofHom g).pt q.pt_id x = g.pt q x :=
  AGp.pt.ext (AGp.alg_val g x)

variable {U : Scheme.{0}} {H : AGp U} {c : T ⟶ U}

def thenMap (g : HomRel F H c) : HomRel E H (b ≫ c) :=
  make (f.hom ≫ g.hom)
    (by rw [Category.assoc,g.over,← Category.assoc,f.over,Category.assoc])
    (fun q => (g.pt (q.pt_comp b c).symm).comp (f.pt rfl))
    (fun _ x => (x.val.pt_comp ..).symm)

@[simp] lemma thenMap_hom (g : HomRel F H c) :
    (f.thenMap g).hom = f.hom ≫ g.hom := rfl

@[simp] lemma thenMap_pt (g : HomRel F H c) {u : U.pt R} (e : Scheme.Hom.pt (b ≫ c) q = u)
    (x : E.pt q) :
    (f.thenMap g).pt e x = g.pt ((q.pt_comp ..).symm.trans e) (f.pt rfl x) :=
  AGp.pt.ext (Scheme.pt.pt_comp ..)

end HomRel

namespace Sec

variable {E F : AGp S} {s : X ⟶ S}
variable {R : Type} [CommRing R] {q : S.pt R}

def map (g : E ⟶ F) : Sec E s →+ Sec F s := (HomRel.ofHom g).push (Category.comp_id s)

@[simp] lemma map_hom (g : E ⟶ F) (a : Sec E s) :
    (map g a).hom = a.hom ≫ g.alg.hom := rfl

@[simp] lemma atPt_map (g : E ⟶ F) (x : X.pt R) (h : s.pt x = q) (a : Sec E s) :
    atPt x h (map g a) = g.pt q (atPt x h a) := by
  subst q
  simp [map]

@[simp] lemma map_id (a : Sec E s) : map (𝟙 E) a = a :=
  ext_pt fun _ => by simp

@[simp] lemma map_comp {G : AGp S} (g : E ⟶ F) (h : F ⟶ G) (a : Sec E s) :
    map (g ≫ h) a = map h (map g a) :=
  ext_pt fun _ => by simp

@[simp] lemma map_addHom (g h : E ⟶ F) (a : Sec E s) :
    map (g+h) a = map g a + map h a :=
  ext_pt fun _ => by simp

@[simp] lemma map_nsmulHom (n : ℕ) (g : E ⟶ F) (a : Sec E s) :
    map (n • g) a = n • map g a :=
  ext_pt fun _ => by simp

lemma nsmul_hom (n : ℕ) (a : Sec E s) :
    (n • a).hom = a.hom ≫ (AGp.Hom.alg (n • 𝟙 E)).hom := by
  rw [← map_hom,map_nsmulHom,map_id]

variable {G : AGp T} {b : S ⟶ T} {t : X ⟶ T}

/-- Section correspondence under a cartesian arrow. -/
def cart (c : AGp.Cart b E G) (e : s ≫ b = t) : Sec E s ≃+ Sec G t where
  __ := (HomRel.ofCart c).push e
  invFun a :=
    ⟨c.alg.pb.lift a.hom s (a.over.trans e.symm), c.alg.pb.lift_snd ..⟩
  right_inv _ := Sec.ext (c.alg.pb.lift_fst ..)
  left_inv a := by
    ext1
    refine c.alg.pb.hom_ext ?_ ?_
    · exact c.alg.pb.lift_fst ..
    · exact (c.alg.pb.lift_snd ..).trans a.over.symm

@[simp] lemma cart_hom (c : AGp.Cart b E G) (e : s ≫ b = t) (a : Sec E s) :
    (cart c e a).hom = a.hom ≫ c.alg.hom := rfl

@[simp] lemma atPt_cart (c : AGp.Cart b E G) (e : s ≫ b = t)
    {r : T.pt R} (x : X.pt R) (h : t.pt x = r) (a : Sec E s) :
    atPt x h (cart c e a) =
      c.pt (by rw [← Scheme.pt.pt_comp,e,h]) (atPt x rfl a) :=
  (HomRel.ofCart c).atPt_push e x h a

end Sec

end OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
