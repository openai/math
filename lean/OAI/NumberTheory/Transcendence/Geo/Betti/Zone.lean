module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Subquot
public import OAI.NumberTheory.Transcendence.Geo.Betti.Germ
public import OAI.NumberTheory.Transcendence.Geo.Betti.Cup

/-!
# Zones and their cochains

Zones are labels 0,1,* on points. Concretely a zone is a pair consisting
of a domain (known part, 0 or 1) and a boundary (0). Its cochains
are **germs** of ambient singular cochains along the domain, vanishing
on the boundary. Thus the * region is unknown.

Zones are a convenient tool for calculus of supports, especially for
proving duality identities.
-/

@[expose] public section
noncomputable section

open Set

namespace OAI.NumberTheory.Transcendence.Betti

/-- Zone on `X`. -/
@[ext] structure Zone (X : Type) where
  dom : Set X
  bd : Set X
  sub : bd ⊆ dom

namespace Zone

variable {X Y Z : Type}

/-- Order by precision, 0 ≤ 1 ≤ *. -/
instance : LE (Zone X) := ⟨fun r s => s.dom ⊆ r.dom ∧ s.bd ⊆ r.bd⟩

lemma le_iff {r s : Zone X} : r ≤ s ↔ s.dom ⊆ r.dom ∧ s.bd ⊆ r.bd := .rfl

instance : PartialOrder (Zone X) where
  le_refl _ := ⟨Subset.rfl, Subset.rfl⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1, g.2.trans h.2⟩
  le_antisymm _ _ h g := Zone.ext (g.1.antisymm h.1) (g.2.antisymm h.2)

instance : Mul (Zone X) := ⟨fun r s =>
  ⟨r.bd ∪ s.bd ∪ (r.dom ∩ s.dom), r.bd ∪ s.bd, subset_union_left⟩⟩

@[simp] lemma mul_dom (r s : Zone X) :
    (r * s).dom = r.bd ∪ s.bd ∪ (r.dom ∩ s.dom) := rfl

@[simp] lemma mul_bd (r s : Zone X) : (r * s).bd = r.bd ∪ s.bd := rfl

/-- Ordinary zone along S. -/
@[simps!] def ord (S : Set X) : Zone X := ⟨S, ∅, empty_subset _⟩

/-- Relative zone vanishing at S. -/
@[simps!] def rel (S : Set X) : Zone X := ⟨univ, S, subset_univ _⟩

/-- Supported zone. -/
abbrev supp (S : Set X) : Zone X := rel Sᶜ

instance : One (Zone X) := ⟨ord univ⟩

@[simp] lemma one_dom : (1 : Zone X).dom = univ := rfl
@[simp] lemma one_bd : (1 : Zone X).bd = ∅ := rfl

instance : CommMonoid (Zone X) where
  mul_comm _ _ := Zone.ext (by simp only [mul_dom]; tauto_set) (union_comm _ _)
  mul_assoc _ _ _ := Zone.ext (by simp only [mul_dom, mul_bd]; tauto_set) (union_assoc _ _ _)
  one_mul r := Zone.ext (by simp [union_eq_right.mpr r.sub]) (by simp)
  mul_one r := Zone.ext (by simp [union_eq_right.mpr r.sub]) (by simp)

instance : IsOrderedMonoid (Zone X) where
  mul_le_mul_left _ _ h _ := ⟨union_subset_union (union_subset_union h.2 Subset.rfl)
    (inter_subset_inter h.1 Subset.rfl), union_subset_union h.2 Subset.rfl⟩

@[simp] lemma mul_self (r : Zone X) : r * r = r :=
  Zone.ext (by simp [union_eq_right.mpr r.sub]) (by simp)

@[simps!] def pre (f : Y → X) (r : Zone X) : Zone Y :=
  ⟨f ⁻¹' r.dom, f ⁻¹' r.bd, preimage_mono r.sub⟩

lemma pre_mono (f : Y → X) : Monotone (pre f) :=
  fun _ _ h => ⟨preimage_mono h.1, preimage_mono h.2⟩

@[simp] lemma pre_one (f : Y → X) : pre f 1 = 1 := rfl

@[simp] lemma pre_mul (f : Y → X) (r s : Zone X) : pre f (r * s) = pre f r * pre f s := rfl

/-! ### Germs of singular cochains -/

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {i j : ℤ}

abbrev stalk (A : Type) [AddCommGroup A] (x : X) :=
  ((Test.all X).sheaf A).stalk x

def germ (x : X) : cochain A X ⟶ₖ stalk A x :=
  (Test.all X).germ x

open CategoryTheory in
abbrev test (f : C(Y, X)) : Test.all Y ⟶ Test.all X :=
  Test.singular.map (TopCat.ofHom f)

abbrev stalkPull (f : C(Y, X)) (y : Y) : stalk A (f y) ⟶ₖ stalk A y :=
  Test.stalkMap A (test f) y

lemma germ_pull (f : C(Y, X)) (y : Y) (a : (cochain A X).E i) :
    (germ y).f i ((pull A f).f i a) = (stalkPull f y).f i ((germ (f y)).f i a) :=
  (Test.stalkMap_germ_apply (test f) y a).symm

abbrev stalkPost (g : A →+ B) (x : X) : stalk A x ⟶ₖ stalk B x :=
  ((Test.all X).sheafPost g).app x

lemma germ_post (g : A →+ B) (x : X) (a : (cochain A X).E i) :
    (germ x).f i ((post X g).f i a) = (stalkPost g x).f i ((germ x).f i a) :=
  rfl

/-- Local vanishing. -/
def Van (S : Set X) (a : (cochain A X).E i) : Prop :=
  ∀ x ∈ S, (germ x).f i a = 0

variable {S T : Set X} {a b : (cochain A X).E i} {R : Type*} [Ring R]

lemma Van.mono (ha : Van S a) (h : T ⊆ S) : Van T a :=
  fun _ hx => ha _ (h hx)

lemma Van.empty : Van ∅ a := fun _ hx => hx.elim

lemma Van.zero : Van S (0 : (cochain A X).E i) := fun _ _ => map_zero _

lemma Van.add (ha : Van S a) (hb : Van S b) : Van S (a+b) :=
  fun x hx => by rw [map_add, ha x hx, hb x hx, zero_add]

lemma Van.neg (ha : Van S a) : Van S (-a) :=
  fun x hx => by rw [map_neg, ha x hx, neg_zero]

lemma Van.sub (ha : Van S a) (hb : Van S b) : Van S (a-b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

lemma Van.d (ha : Van S a) (h : i+1=j) : Van S ((cochain A X).d h a) :=
  fun x hx => by rw [← Cx.Hom.comm, ha x hx, map_zero]

lemma Van.pull (ha : Van S a) (f : C(Y, X)) {T : Set Y} (h : T ⊆ f ⁻¹' S) :
    Van T ((pull A f).f i a) :=
  fun y hy => by rw [germ_pull, ha _ (h hy), map_zero]

lemma Van.post (ha : Van S a) (g : A →+ B) : Van S ((post X g).f i a) :=
  fun x hx => by rw [germ_post, ha _ hx, map_zero]

lemma Van.smul [Module R A] (ha : Van S a) (r : R) : Van S (r • a) := by
  change Van S (((cochain A X).smulMap r).f i a)
  rw [← post_smul]
  exact ha.post _

/-- Cochains locally vanishing. -/
def vanCx (A : Type) [AddCommGroup A] (S : Set X) : (cochain A X).Subcomplex where
  obj _ := ⟨⟨⟨Van S, Van.add⟩, Van.zero⟩, Van.neg⟩
  d_mem h _ ha := Van.d ha h

lemma mem_vanCx : a ∈ vanCx A S i ↔ Van S a := .rfl

instance [Module R A] : (vanCx A S).Stable R where
  smul_mem r _ ha := Van.smul ha r

/-! ### Zone cochains -/

/-- Cochains along Dom, vanishing at Bd. -/
def cx (A : Type) [AddCommGroup A] (r : Zone X) : Cx :=
  (vanCx A r.bd).subquot (vanCx A r.dom)

variable {r : Zone X} {s : Zone Y} {t : Zone Z}

instance [Module R A] : (cx A r).Scalar R := by unfold cx; infer_instance

abbrev H (A : Type) [AddCommGroup A] (r : Zone X) (i : ℤ) := (cx A r).H i

/-- Represent a zone cochain. -/
def elt (r : Zone X) (a : (cochain A X).E i) (ha : Van r.bd a) : (cx A r).E i :=
  ((vanCx A r.bd).πsq (vanCx A r.dom)).f i ⟨a, ha⟩

theorem elt_surj (x : (cx A r).E i) : ∃ a ha, elt r a ha = x := by
  obtain ⟨⟨a,ha⟩,eq⟩ := (vanCx A r.bd).πsq_surjective (vanCx A r.dom) i x
  exact ⟨a, ha, eq⟩

theorem elt_eq_zero (ha : Van r.bd a) : elt r a ha = 0 ↔ Van r.dom a :=
  (vanCx A r.bd).πsq_eq_zero (vanCx A r.dom) _

/-- Evaluation on known part. -/
def atPt {x : X} (hx : x ∈ r.dom) : cx A r ⟶ₖ stalk A x :=
  ((vanCx A r.dom).comap (vanCx A r.bd).ι).desc ((germ x).comp (vanCx A r.bd).ι)
    (fun _ _ h => h x hx)

@[simp] lemma atPt_elt {x : X} (hx : x ∈ r.dom) (ha : Van r.bd a) :
    (atPt hx).f i (elt r a ha) = (germ x).f i a := rfl

lemma atPt_bd {x : X} (hx : x ∈ r.bd) (u : (cx A r).E i) :
    (atPt (r.sub hx)).f i u = 0 := by
  obtain ⟨a,ha,rfl⟩ := elt_surj u
  rw [atPt_elt, ha x hx]

lemma eq_zero_of_at {u : (cx A r).E i}
    (h : ∀ (x) (hx : x ∈ r.dom), (atPt hx).f i u = 0) :
    u = 0 := by
  obtain ⟨a,ha,rfl⟩ := elt_surj u
  exact (elt_eq_zero _).mpr h

lemma at_ext {u v : (cx A r).E i}
    (h : ∀ (x) (hx : x ∈ r.dom), (atPt hx).f i u = (atPt hx).f i v) : u = v :=
  sub_eq_zero.mp (eq_zero_of_at fun x hx => by rw [map_sub, h x hx, sub_self])

lemma elt_eq (ha : Van r.bd a) (hb : Van r.bd b) :
    elt r a ha = elt r b hb ↔ ∀ x ∈ r.dom, (germ x).f i a = (germ x).f i b :=
  ⟨fun h _ hx => congrArg ((atPt hx).f i) h, fun h => at_ext h⟩

@[simp] lemma elt_zero : elt r (0 : (cochain A X).E i) Van.zero = 0 := rfl

lemma add_elt (ha : Van r.bd a) (hb : Van r.bd b) :
    elt r a ha + elt r b hb = elt r (a+b) (ha.add hb) := rfl

lemma neg_elt (ha : Van r.bd a) : -elt r a ha = elt r (-a) ha.neg := rfl

lemma sub_elt (ha : Van r.bd a) (hb : Van r.bd b) :
    elt r a ha - elt r b hb = elt r (a-b) (ha.sub hb) := rfl

lemma smul_elt [Module R A] (ha : Van r.bd a) (u : R) :
    u • elt r a ha = elt r (u • a) (ha.smul u) := rfl

lemma d_elt (h : i+1=j) (ha : Van r.bd a) :
    (cx A r).d h (elt r a ha) = elt r _ (ha.d h) := rfl

lemma isGE : (cx A r).IsGE 0 := by
  intro i hi
  have := (SS.isGE (A := A) (K := sing X)) i hi
  refine ⟨fun u v => ?_⟩
  obtain ⟨a,ha,rfl⟩ := elt_surj u
  obtain ⟨b,hb,rfl⟩ := elt_surj v
  obtain rfl : a = b := Subsingleton.elim _ _
  rfl

/-! ### Pullback -/

def pullZ (f : C(Y, X)) (h : pre f r ≤ s) : cx A r ⟶ₖ cx A s :=
  (pull A f).subquot (fun _ _ ha => Van.pull ha _ h.2) (fun _ _ ha => Van.pull ha _ h.1)

lemma pullZ_linear (R : Type*) [Ring R] [Module R A] (f : C(Y, X)) (h : pre f r ≤ s) :
    (pullZ (A := A) f h).Linear R :=
  (pull_linear R f).subquot _ _

lemma pullZ_elt (f : C(Y, X)) (h : pre f r ≤ s) (ha : Van r.bd a) :
    (pullZ f h).f i (elt r a ha) = elt s _ (ha.pull f h.2) := rfl

lemma pullZ_id :
    pullZ (A := A) (.id X) (show pre _ r ≤ r from le_rfl) = Cx.Hom.id _ := by
  ext i u; obtain ⟨a,ha,rfl⟩ := elt_surj u; cases i <;> rfl

lemma pullZ_comp (f : C(Y, X)) (g : C(Z, Y)) (h : pre f r ≤ s) (k : pre g s ≤ t) :
    (pullZ g k).comp (pullZ (A := A) f h) =
      pullZ (f.comp g) ((pre_mono g h).trans k) := by
  ext i u; obtain ⟨a,ha,rfl⟩ := elt_surj u; cases i <;> rfl

lemma at_pullZ {y : Y} (f : C(Y, X)) (h : pre f r ≤ s) (hy : y ∈ s.dom) (u : (cx A r).E i) :
    (atPt hy).f i ((pullZ f h).f i u) =
      (stalkPull f y).f i ((atPt (show f y ∈ r.dom from h.1 hy)).f i u) := by
  obtain ⟨a,ha,rfl⟩ := elt_surj u
  rw [pullZ_elt, atPt_elt, atPt_elt, germ_pull]

variable {r' r'' : Zone X}

def relax (h : r ≤ r') : cx A r ⟶ₖ cx A r' := pullZ (.id X) h

lemma relax_linear (R : Type*) [Ring R] [Module R A] (h : r ≤ r') :
    (relax (A := A) h).Linear R := pullZ_linear R _ _

lemma relax_elt (h : r ≤ r') (ha : Van r.bd a) :
    (relax h).f i (elt r a ha) = elt r' a (ha.mono h.2) := by cases i <;> rfl

lemma at_relax (h : r ≤ r') {x} (hx : x ∈ r'.dom) (u : (cx A r).E i) :
    (atPt hx).f i ((relax h).f i u) = (atPt (h.1 hx)).f i u := by
  obtain ⟨a,ha,rfl⟩ := elt_surj u
  rw [relax_elt, atPt_elt, atPt_elt]

lemma relax_id : relax (A := A) (le_refl r) = Cx.Hom.id _ := pullZ_id

lemma relax_comp (h : r ≤ r') (k : r' ≤ r'') :
    (relax k).comp (relax (A := A) h) = relax (h.trans k) :=
  pullZ_comp (.id X) (.id X) h k

lemma pullZ_relax (h : r ≤ r') (f : C(Y, X)) (k : pre f r' ≤ s) :
    (pullZ f k).comp (relax (A := A) h) = pullZ f ((pre_mono f h).trans k) :=
  pullZ_comp (.id X) f h k

lemma relax_pullZ {s' : Zone Y} (f : C(Y, X)) (h : pre f r ≤ s) (k : s ≤ s') :
    (relax k).comp (pullZ (A := A) f h) = pullZ f (h.trans k) :=
  pullZ_comp f (.id Y) h k

section Cohom

variable {K : Type} [Ring K]

def pullZH (f : C(Y, X)) (h : pre f r ≤ s) : H K r i →ₗ[K] H K s i :=
  (pullZ f h).HLinear (pullZ_linear K _ _) i

lemma pullZH_apply (f : C(Y, X)) (h : pre f r ≤ s) (x : H K r i) :
    pullZH f h x = (pullZ f h).H i x := rfl

lemma pullZH_id (x : H K r i) :
    pullZH (.id X) (show pre _ r ≤ r from le_rfl) x = x := by
  rw [pullZH_apply, pullZ_id, Cx.Hom.id_H]; rfl

lemma pullZH_comp (f : C(Y, X)) (g : C(Z, Y))
    (h : pre f r ≤ s) (k : pre g s ≤ t) (x : H K r i) :
    pullZH g k (pullZH f h x) = pullZH (f.comp g) ((pre_mono g h).trans k) x := by
  erw [pullZH_apply, pullZH_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, pullZ_comp]
  exact (pullZH_apply _ _ _).symm

lemma pullZH_congr (f g : C(Y, X)) (h : pre f r ≤ s) (k : pre g r ≤ s)
    (e : f = g) (x : H K r i) :
    pullZH f h x = pullZH g k x := by subst e; rfl

def relaxH (h : r ≤ r') : H K r i →ₗ[K] H K r' i := pullZH (.id X) h

lemma relaxH_apply (h : r ≤ r') (x : H K r i) :
    relaxH h x = (relax h).H i x := rfl

lemma relaxH_id (x : H K r i) : relaxH (le_refl r) x = x := pullZH_id x

lemma relaxH_comp (h : r ≤ r') (k : r' ≤ r'') (x : H K r i) :
    relaxH k (relaxH h x) = relaxH (h.trans k) x :=
  pullZH_comp (.id X) (.id X) h k x

lemma pullZH_relax (h : r ≤ r') (f : C(Y, X)) (k : pre f r' ≤ s) (x : H K r i) :
    pullZH f k (relaxH h x) = pullZH f ((pre_mono f h).trans k) x :=
  pullZH_comp (.id X) f h k x

lemma relax_pullZH {s' : Zone Y} (f : C(Y, X)) (h : pre f r ≤ s)
    (k : s ≤ s') (x : H K r i) :
    relaxH k (pullZH f h x) = pullZH f (h.trans k) x :=
  pullZH_comp f (.id Y) h k x

end Cohom

/-! ### Change of coefficients -/

def postZ (g : A →+ B) : cx A r ⟶ₖ cx B r :=
  (post X g).subquot (fun _ _ ha => Van.post ha _) (fun _ _ ha => Van.post ha _)

lemma postZ_elt (g : A →+ B) (ha : Van r.bd a) :
    (postZ g).f i (elt r a ha) = elt r _ (ha.post g) := rfl

lemma post_pullZ (g : A →+ B) (f : C(Y, X)) (h : pre f r ≤ s) :
    (postZ g).comp (pullZ f h) = (pullZ f h).comp (postZ g) := by
  ext i u; obtain ⟨a,ha,rfl⟩ := elt_surj u; cases i <;> rfl

lemma post_relax (g : A →+ B) (h : r ≤ r') :
    (postZ g).comp (relax h) = (relax h).comp (postZ g) := post_pullZ ..

/-! ### Exact sequences -/

lemma relax_zero (h : r ≤ r') (hz : r'.dom ⊆ r.bd) : relax (A := A) h = 0 := by
  ext i u
  obtain ⟨a,ha,rfl⟩ := elt_surj u
  rw [relax_elt]
  exact (elt_eq_zero _).mpr (ha.mono hz)

lemma relax_inj (h : r ≤ r') (hi : r.dom ⊆ r'.dom ∪ r.bd) :
    Function.Injective ((relax (A := A) h).f i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨a,ha,rfl⟩ := elt_surj u
  rw [relax_elt, elt_eq_zero] at hu
  exact (elt_eq_zero _).mpr fun _ hx => (hi hx).elim (hu _) (ha _)

lemma relax_surj (h : r ≤ r') (hs : r.bd ⊆ r'.bd) :
    Function.Surjective ((relax (A := A) h).f i) := by
  intro u
  obtain ⟨a,ha,rfl⟩ := elt_surj u
  exact ⟨elt _ _ (ha.mono hs), relax_elt _ _⟩

lemma relax_exact (h : r ≤ r') (k : r' ≤ r'') (he : r.bd = r''.dom) :
    Function.Exact ((relax (A := A) h).f i) ((relax k).f i) := by
  intro u
  constructor
  · obtain ⟨a,_,rfl⟩ := elt_surj u
    rw [relax_elt, elt_eq_zero, ← he]
    exact fun ha => ⟨elt _ _ ha, relax_elt _ _⟩
  · rintro ⟨v,rfl⟩
    change ((relax k).comp _).f i v = 0
    rw [relax_comp, relax_zero _ he.ge]
    rfl

lemma relax_shortExact (h : r ≤ r') (k : r' ≤ r'') (he : r.bd = r''.dom)
    (hi : r.dom = r'.dom) (hs : r'.bd = r''.bd) :
    Cx.ShortExact (relax (A := A) h) (relax k) where
  exact _ := relax_exact h k he
  inj _ := relax_inj _ (by rw [hi]; exact subset_union_left)
  surj _ := relax_surj _ hs.le

omit [TopologicalSpace X] in
lemma ord_le_ord (h : S ⊆ T) : ord T ≤ ord S := ⟨h, Subset.rfl⟩

omit [TopologicalSpace X] in
lemma le_ord (r : Zone X) : r ≤ ord r.dom := ⟨Subset.rfl, empty_subset _⟩

omit [TopologicalSpace X] in
lemma rel_le_rel (h : S ⊆ T) : rel T ≤ rel S := ⟨Subset.rfl, h⟩

omit [TopologicalSpace X] in
lemma rel_le_one (S : Set X) : rel S ≤ 1 := le_ord _

lemma shortExact (r : Zone X) :
    Cx.ShortExact (relax (A := A) r.le_ord) (relax (ord_le_ord r.sub)) :=
  relax_shortExact _ _ rfl rfl rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma pre_ord {f : Y → X} {U : Set Y} (h : MapsTo f U S) :
    pre f (ord S) ≤ ord U := ⟨h, empty_subset _⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma pre_rel {f : Y → X} {U : Set Y} (h : MapsTo f U S) :
    pre f (rel S) ≤ rel U := ⟨Subset.rfl, h⟩

lemma pullZ_qiso (f : C(Y, X)) (h : pre f r ≤ s)
    (hd : (pullZ (A := A) f (pre_ord (show MapsTo f s.dom r.dom from h.1))).Qiso)
    (hb : (pullZ (A := A) f (pre_ord (show MapsTo f s.bd r.bd from h.2))).Qiso) :
    (pullZ (A := A) f h).Qiso :=
  ((shortExact r).maps (shortExact s) (pullZ f h) _ _
    (by rw [relax_pullZ,pullZ_relax]) (by rw [relax_pullZ,pullZ_relax])).left hd hb

/-! ### Comparison morphism -/

/-- Canonical map from singular cochains. -/
def toAll (A X : Type) [AddCommGroup A] [TopologicalSpace X] :
    cochain A X ⟶ₖ cx A (1 : Zone X) where
  f _ :=
    { toFun := fun a => elt 1 a Van.empty
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm _ _ := rfl

lemma toAll_apply (a : (cochain A X).E i) : (toAll A X).f i a = elt 1 a Van.empty := rfl

lemma toAll_surj : Function.Surjective ((toAll A X).f i) := by
  intro u
  obtain ⟨a,_,rfl⟩ := elt_surj u
  exact ⟨a,rfl⟩

lemma toAll_linear [Module R A] : (toAll A X).Linear R := fun _ _ _ => rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma preOne (f : Y → X) : pre f 1 ≤ 1 := le_rfl

lemma pull_toAll (f : C(Y, X)) :
    (pullZ f (preOne f)).comp (toAll A X) = (toAll A Y).comp (pull A f) := rfl

lemma post_toAll (g : A →+ B) :
    (postZ g).comp (toAll A X) = (toAll B X).comp (post X g) := rfl

end Zone
end OAI.NumberTheory.Transcendence.Betti
