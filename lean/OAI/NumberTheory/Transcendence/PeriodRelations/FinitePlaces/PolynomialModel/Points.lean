module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Posts

Geometric points used for detection on PolynomialModel.

## Conventions

* `P.B` is the test ring; `Loc p P.B` is its localization at p.
* Both are strictly local (in fact algebraically closed residue fields).
* `P.B` injects into `Loc p P.B`, and can be viewed as the inverse image
of a valuation subring in the latter's residue field.
* We use these as pro-objects of PolynomialModel: an arbitrary point `P.Pt D` is
a model map from a neighborhood, unique up to refinement. Bigger rings
are not necessary; our detector produces points in this small universe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel

open CategoryTheory IsLocalRing

/-- Ground assumptions for the detector. No residue-field closure required. -/
structure Ground (R : Type) [CommRing R] (p : ℕ) : Prop where
  domain : IsDomain R
  valuation : ValuationRing R
  charZero : CharZero R
  prime : p.Prime
  nunit : ¬ IsUnit (p : R)
  radical {x : R} : ¬ IsUnit x → ∃ n : ℕ, (p : R) ∣ x^n
  cofinal {x : R} : x ≠ 0 → ∃ n : ℕ, x ∣ (p : R)^n

structure Post (R : Type) [CommRing R] (p : ℕ) where
  B : Type
  [comm : CommRing B]
  [alg : Algebra R B]
  [hen : HenselianLocalRing B]
  [hen' : HenselianLocalRing (Loc p B)]
  [closed : IsAlgClosed (ResidueField B)]
  [closed' : IsAlgClosed (ResidueField (Loc p B))]
  nunit : ¬ IsUnit (p : B)
  injective : Function.Injective (algebraMap B (Loc p B))
  test (x : Loc p B) : (∃ y : B, algebraMap B _ y = x) ∨
    ∃ y : B, algebraMap B _ y * x = 1
  /-- Approximation property: finitely presented data on B (with
  equations but no inequations) descend to some stage modeled by PolynomialModel. -/
  approx {A : Type} [CommRing A] [Algebra R A] [Algebra.FinitePresentation R A]
    (x : A →ₐ[R] B) : ∃ (D : PolynomialModel R p) (f : A →ₐ[R] D.A) (y : D.A →ₐ[R] B), y.comp f = x

attribute [instance] Post.comm Post.alg Post.hen Post.hen' Post.closed Post.closed'

variable {R : Type} [CommRing R] {p : ℕ}

namespace Post

/-- Points. -/
abbrev Pt (P : Post R p) (D : PolynomialModel R p) := D.A →ₐ[R] P.B

@[implicit_reducible] def pt (P : Post R p) : PolynomialModel R p ⥤ Type where
  obj := P.Pt
  map f := ↾fun x ↦ x.comp f.algh

/-- Geometric-pointed neighborhoods of P. Arrows point to coarser. -/
abbrev Nhd (P : Post R p) := P.pt.Elements

variable (P : Post R p) {D E : PolynomialModel R p}

@[implicit_reducible] def pair (x : P.Pt D) (y : P.Pt E) :
    P.Pt (tensor D E) := Algebra.TensorProduct.lift x y (fun _ _ ↦ .all ..)

lemma pair_fst (x : P.Pt D) (y : P.Pt E) : (P.pair x y).comp (proj1 D E).algh = x := by
  ext
  simp [proj1, pair]
  erw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul]
  simp
lemma pair_snd (x : P.Pt D) (y : P.Pt E) : (P.pair x y).comp (proj2 D E).algh = y := by
  ext
  simp [proj2, pair]
  erw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul]
  simp

lemma zeros (x : P.Pt D) {s : Set D.A} (hs : s.Finite) (h : ∀ a ∈ s, x a = 0) :
    ∃ (E : PolynomialModel R p) (f : E ⟶ D) (y : P.Pt E), y.comp f.algh = x ∧
      ∀ a ∈ s, f.algh a = 0 := by
  let I := Ideal.span s
  have : Algebra.FinitePresentation R (D.A ⧸ I) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span hs)
  let z := Ideal.Quotient.liftₐ I x (show I ≤ RingHom.ker x from Ideal.span_le.mpr h)
  obtain ⟨E,f,y,e⟩ := P.approx z
  refine ⟨E, hom (f.comp (Ideal.Quotient.mkₐ R I)), y, ?_, ?_⟩
  · rw [hom_algh, ← AlgHom.comp_assoc, e]
    rfl
  · intro a ha
    simp

    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show a ∈ I from Ideal.subset_span ha), map_zero]

lemma equalize {A : Type} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (x : P.Pt D) {a b : A →ₐ[R] D.A} (e : x.comp a = x.comp b) :
    ∃ (E : PolynomialModel R p) (f : E ⟶ D) (y : P.Pt E), y.comp f.algh = x ∧
      f.algh.comp a = f.algh.comp b := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  obtain ⟨E,f,y,hy,h⟩ := P.zeros x (s.finite_toSet.image (fun t ↦ a t - b t)) (by
    rintro _ ⟨t, -, rfl⟩
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun e t)
  refine ⟨E, f, y, hy, AlgHom.ext_of_adjoin_eq_top hs (fun t ht ↦ ?_)⟩
  have ht' := h _ ⟨t,ht,rfl⟩
  rw [map_sub, sub_eq_zero] at ht'
  exact ht'

instance : IsCofiltered P.Nhd where
  nonempty := ⟨P.pt.elementsMk (ofSmooth R p R) (Algebra.ofId R P.B)⟩
  cone_objs X Y :=
    ⟨P.pt.elementsMk _ (P.pair X.2 Y.2), ⟨proj1 .., P.pair_fst ..⟩, ⟨proj2 .., P.pair_snd ..⟩, trivial⟩
  cone_maps {X Y} f g := by
    obtain ⟨E,h,y,hy,eq⟩ := P.equalize X.2 (f.2.trans g.2.symm)
    exact ⟨P.pt.elementsMk E y, ⟨h,hy⟩, Functor.Elements.hom_ext (hom_ext eq)⟩

/-! Valuation-theoretic description. -/

abbrev eta := Loc p P.B
abbrev k := ResidueField P.eta

abbrev j : P.B →+* P.eta := algebraMap _ _
abbrev res : P.B →+* P.k := (residue _).comp P.j

lemma of_residue_zero (x : P.eta) (h : residue _ x = 0) : ∃ y : P.B, P.j y = x := by
  rcases P.test x with h' | ⟨y,e⟩
  · exact h'
  · apply False.elim
    replace e := congrArg (residue _) e
    rw [map_mul, map_one, h, mul_zero] at e
    exact zero_ne_one e

/-- The image of the test ring in the geometric residue field. -/
def v : ValuationSubring P.k where
  toSubring := P.res.range
  mem_or_inv_mem' := by
    rintro x
    obtain ⟨x,rfl⟩ := residue_surjective x
    rcases P.test x with ⟨y,e⟩ | ⟨y,e⟩
    · exact .inl ⟨y, congrArg (residue _) e⟩
    · refine .inr ⟨y, eq_inv_of_mul_eq_one_left ?_⟩
      simpa using congrArg (residue _) e

lemma mem_v (x : P.k) : x ∈ P.v ↔ ∃ y : P.B, P.res y = x := Iff.rfl

lemma boundary (x : P.eta) :
    residue _ x ∈ P.v ↔ ∃ y : P.B, P.j y = x := by
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨y,e⟩ := P.of_residue_zero (P.j b - x) (by rw [map_sub, sub_eq_zero]; exact h)
    exact ⟨b-y, by rw [map_sub,e,sub_sub_cancel]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y,rfl⟩

lemma v_p : (p : P.k) ∈ P.v := ⟨p, map_natCast ..⟩

lemma p_ne : (p : P.k) ≠ 0 := by
  have h := (unit_loc p P.B).map (residue _)
  rwa [map_natCast, isUnit_iff_ne_zero] at h

lemma v_cofinal (x : P.k) : ∃ n : ℕ, x * (p : P.k)^n ∈ P.v := by
  obtain ⟨x,rfl⟩ := residue_surjective x
  obtain ⟨⟨y,⟨_,n,rfl⟩⟩,e⟩ := IsLocalization.surj (Submonoid.powers (p : P.B)) x
  refine ⟨n, y, ?_⟩
  change x * P.j ((p : P.B)^n) = P.j y at e
  unfold res
  rw [RingHom.comp_apply, ← e, map_mul, map_pow, map_pow, map_natCast, map_natCast]

lemma not_v_inv_p : (p : P.k)⁻¹ ∉ P.v := by
  intro h
  obtain ⟨x,ex⟩ := (isUnit_iff_exists_inv.mp (unit_loc p P.B))
  have e : (p : P.k) * residue _ x = 1 := by simpa using congrArg (residue _) ex
  rw [← eq_inv_of_mul_eq_one_right e] at h
  obtain ⟨y,rfl⟩ := (P.boundary _).mp h
  apply P.nunit
  rw [isUnit_iff_exists_inv]
  exact ⟨y, P.injective (by rw [map_mul,map_natCast,map_one]; exact ex)⟩

lemma faithful_B (g : Ground R p) :
    Function.Injective (algebraMap R P.B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra nx
  obtain ⟨n,y,e⟩ := g.cofinal nx
  have : (p:P.B)^n = 0 := by
    simpa [hx] using congrArg (algebraMap R P.B) e
  exact pow_ne_zero n P.p_ne (by simpa using congrArg P.res this : (p:P.k)^n = 0)

lemma faithful_k (g : Ground R p) :
    Function.Injective (algebraMap R P.k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra nx
  obtain ⟨n,y,e⟩ := g.cofinal nx
  exact pow_ne_zero n P.p_ne (by simpa [hx] using congrArg (algebraMap R P.k) e :
    (p:P.k)^n = 0)

lemma v_base (x : R) : algebraMap R P.k x ∈ P.v :=
  ⟨algebraMap R P.B x, (IsScalarTower.algebraMap_apply R P.B P.k x).symm⟩

lemma lift_elem (x : P.B) : ∃ (D : PolynomialModel R p) (y : P.Pt D) (a : D.A), y a = x :=
  ⟨line R p, Polynomial.aeval x, Polynomial.X, Polynomial.aeval_X ..⟩

end Post

/-- An inactive-branch predicate closed down the tree. For applications,
"the restriction of a given section is zero". -/
structure Barrier (D : PolynomialModel R p) where
  hit {E : PolynomialModel R p} : (E ⟶ D) → Prop
  mono {E F : PolynomialModel R p} (a : F ⟶ E) {b : E ⟶ D} : hit b → hit (a ≫ b)
  null {E : PolynomialModel R p} (b : E ⟶ D) (h : Null E) : hit b
  trim {E F : PolynomialModel R p} {a : F ⟶ E} (b : E ⟶ D) (h : Trim a) :
    hit (a ≫ b) → hit b
  nis {E F : PolynomialModel R p} {a : F ⟶ E} (b : E ⟶ D) (h : Nis a) :
    hit (a ≫ b) → hit b
  cut {E : PolynomialModel R p} (b : E ⟶ D) {x y : E.A} (s : Cut E x y) :
    hit (s.l ≫ b) → hit (s.r ≫ b) → hit b
  split {E : PolynomialModel R p} (b : E ⟶ D) {q n} (s : Splitter E q n) :
    hit (s.f ≫ b) → hit b

/-- Ordinary point detection (e.g. for sheaves with no derived localization).
A barrier hit at every post is hit at the root. -/
def EnoughPosts : Prop :=
  ∀ {R : Type} [CommRing R] {p : ℕ}, Ground R p →
    ∀ {D : PolynomialModel R p} (S : Barrier D), (∀ (P : Post R p) (x : P.Pt D),
      ∃ (E : PolynomialModel R p) (f : E ⟶ D) (y : P.Pt E), y.comp f.algh = x ∧ S.hit f) →
        S.hit (𝟙 D)

/-! ## Brown-Gersten criterion -/

/-- A map between cut squares; no hypothesis on the relationship of coordinates. -/
structure Cut.Hom {D E : PolynomialModel R p} {x y : D.A} {z w : E.A}
    (s : Cut D x y) (t : Cut E z w) where
  base : D ⟶ E
  left : s.L ⟶ t.L
  right : s.F ⟶ t.F
  mid : s.M ⟶ t.M
  wl : s.l ≫ base = left ≫ t.l
  wr : s.r ≫ base = right ≫ t.r
  wi : s.i ≫ left = mid ≫ t.i
  wj : s.j ≫ right = mid ≫ t.j

universe u

/-- Mayer-Vietoris data used in the criterion. We only record weak
pointed-set consequences. The last two axioms are:

* extension across a cut when zero on the overlap;
* if zero on both sides, the gluing obstruction comes from a section on
  the overlap. Whenever it extends (in a comparison of squares), there
  is no obstruction.

We can always use symmetry of cuts if needed. -/
structure Mayer (R : Type) [CommRing R] (p : ℕ) where
  H : ℤ → PolynomialModel R p → Type u
  [zero : ∀ i D, Zero (H i D)]
  pull {D E : PolynomialModel R p} {i : ℤ} : (D ⟶ E) → H i E → H i D
  pull_id {D : PolynomialModel R p} {i : ℤ} (x : H i D) : pull (𝟙 D) x = x
  pull_comp {D E F : PolynomialModel R p} (a : D ⟶ E) (b : E ⟶ F) {i} (x : H i F) :
    pull (a ≫ b) x = pull a (pull b x)
  pull_zero {D E : PolynomialModel R p} (a : D ⟶ E) {i} : pull a (0 : H i E) = 0

  null {D : PolynomialModel R p} (h : Null D) {i} (x : H i D) : x = 0
  trim {D E : PolynomialModel R p} {f : D ⟶ E} (h : Trim f) {i} {x : H i E} :
    pull f x = 0 → x = 0
  nis {D E : PolynomialModel R p} {f : D ⟶ E} (h : Nis f) {i} {x : H i E} :
    pull f x = 0 → x = 0
  split {D : PolynomialModel R p} {q n} (s : Splitter D q n) {i} {x : H i D} :
    pull s.f x = 0 → x = 0
  extend {D : PolynomialModel R p} {x y} (s : Cut D x y) {i} (a : H i s.L) (h : pull s.i a = 0) :
    ∃ b : H i D, pull s.l b = a
  obstruction {D : PolynomialModel R p} {x y} (s : Cut D x y) {i} (b : H i D)
    (hl : pull s.l b = 0) (hr : pull s.r b = 0) :
    ∃ (n : ℤ) (m : H n s.M), ∀ {E : PolynomialModel R p} {z w} {t : Cut E z w}
      (f : t.Hom s), (∃ c, pull f.mid m = pull t.i c) → pull f.base b = 0

attribute [instance] Mayer.zero
attribute [simp] Mayer.pull_id Mayer.pull_zero

/-- If all the stalks vanish, all groups vanish. -/
def Detector : Prop :=
  ∀ {R : Type} [CommRing R] {p : ℕ}, Ground R p →
    ∀ T : Mayer.{u} R p, (∀ (P : Post R p) (D : PolynomialModel R p) (x : P.Pt D)
      (i : ℤ) (a : T.H i D), ∃ (E : PolynomialModel R p) (f : E ⟶ D) (y : P.Pt E),
      y.comp f.algh = x ∧ T.pull f a = 0) → ∀ D i (a : T.H i D), a = 0

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel
