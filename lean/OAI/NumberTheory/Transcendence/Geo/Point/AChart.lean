module

import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen

/-! # Algebraic affine charts

We use `AChart f` to package an affine open of a scheme together with
coordinates as a closed subscheme of affine space over the base.
We include construction and manipulation via raw coordinates.

`pt.Reads` is a helper for evaluation without assuming the test ring local.
-/

public section
noncomputable section

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

namespace Scheme.pt

/-- Evaluation into a not necessarily local ring. -/
@[expose] def Reads (x : X.pt A) (s : X.Raw) (a : A) : Prop :=
  x.hom.rawMap s = Sp.raw a

variable {x : X.pt A} {s t : X.Raw} {a b : A}

lemma Reads.unique (h : x.Reads s a) (h' : x.Reads s b) : a = b :=
  Sp.raw_injective (h.symm.trans h')

lemma reads_pt_iff (x : X.pt A) (f : X ⟶ Y) (s : Y.Raw) (a : A) :
    (f.pt x).Reads s a ↔ x.Reads (f.rawMap s) a := by
  change (x.hom ≫ f).rawMap s = _ ↔ _
  rw [Hom.comp_rawMap]
  rfl

lemma reads_raw (x : (Sp R).pt A) (r : R) :
    x.Reads (Sp.raw r) (x.toRingHom r) := by
  change x.hom.spCoord r = _
  funext y
  rw [Hom.spCoord_apply, Sp.raw_apply]
  nth_rw 1 [← Sp.pt_toRingHom ((Sp A).ptOs y)]
  rw [pt_hom, Sp.toRingHom_map]
  rfl

lemma Reads.map (h : x.Reads s a) (f : A →+* B) :
    (x.map f).Reads s (f a) := by
  rw [← pt_hom, reads_pt_iff]
  rw [show x.hom.rawMap s = _ from h]
  simpa using reads_raw (Sp.pt f) a

lemma Reads.congr (h : x.Reads s a) (he : ∀ y, s (x.hom y) = t (x.hom y)) :
    x.Reads t a := by
  rw [Reads, ← h]
  funext y
  rw [Hom.rawMap_apply, Hom.rawMap_apply, he]

lemma Reads.eval [IsLocalRing A] (h : x.Reads s a) :
    x.eval s = a := by
  have e := eval_pt x.hom (Sp.pt (.id A)) s
  rw [pt_hom_id, h, Sp.eval_raw, Sp.toRingHom_pt] at e
  exact e

lemma exists_reads_of_reg (x : X.pt A)
    (h : ∀ y, X.RegAt (x.hom y) s) : ∃ a, x.Reads s a := by
  obtain ⟨a, ha⟩ := Sp.exists_raw (x.hom.rawMap s)
    fun y _ => (h y).map _ y
  exact ⟨a, ha.symm⟩

lemma reads_of_reg [IsLocalRing A] (x : X.pt A) (h : X.RegAt x.support s) :
    x.Reads s (x.eval s) := by
  obtain ⟨u, hm, hu⟩ := h.exists_regOn
  obtain ⟨a, ha⟩ := x.exists_reads_of_reg
    fun y => hu _ ((x.specializes_support y).mem_open u.isOpen hm)
  rwa [ha.eval]

lemma reads_eval₂ {I : Type*} (f : X ⟶ Sp R) (x : X.pt A)
    (z : I → X.Raw) (v : I → A) (h : ∀ i, x.Reads (z i) (v i))
    (p : MvPolynomial I R) :
    x.Reads (eval₂ f.spCoord z p)
      (eval₂ (f.pt x).toRingHom v p) := by
  unfold Reads
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C, eval₂_C]
    exact (reads_pt_iff ..).mp (reads_raw (f.pt x) a)
  | add _ _ ih jh => rw [eval₂_add, eval₂_add, map_add, map_add, ih, jh]
  | mul_X _ i ih =>
    rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, map_mul, map_mul, ih, h i]

end Scheme.pt

/-! ## Affine point dictionary -/

namespace IsAffineOpen

variable {U : X.Opens} (h : IsAffineOpen U)

/-- Universal point of the affine open. -/
def genericPt : X.pt Γ(X, U) :=
  ⟨h.fromSpec⟩

lemma generic_mem (y : Sp Γ(X, U)) : h.genericPt.hom y ∈ U :=
  h.range_fromSpec.le ⟨y, rfl⟩

lemma exists_map_generic (x : X.pt A) (hx : ∀ y, x.hom y ∈ U) :
    ∃ f, h.genericPt.map f = x := by
  let z : (Sp Γ(X, U)).pt A :=
    ⟨IsOpenImmersion.lift h.fromSpec x.hom (by rintro _ ⟨y, rfl⟩; exact h.range_fromSpec.ge (hx y))⟩
  refine ⟨z.toRingHom, ?_⟩
  rw [← Scheme.pt.pt_hom, Sp.pt_toRingHom]
  exact Scheme.pt.ext (IsOpenImmersion.lift_fac ..)

set_option backward.isDefEq.respectTransparency false in
lemma generic_reads (a : Γ(X, U)) :
    h.genericPt.Reads (X.rawOf U a) a := by
  -- Compare the germ computation also used in Geo.Smooth.Affine.
  change h.fromSpec.rawMap _ = _
  funext y
  have hy : h.fromSpec y ∈ U := h.generic_mem y
  rw [Scheme.Hom.rawMap_apply, X.rawOf_apply a hy, Scheme.Hom.mapOs_germOs, Sp.raw_eq_germ,
    h.fromSpec_app_self, ConcreteCategory.comp_apply, Scheme.germOs_res]
  rfl

lemma eq_of_reads {s t : X.Raw} {a}
    (hs : h.genericPt.Reads s a) (ht : h.genericPt.Reads t a)
    (x : X) (hx : x ∈ U) : s x = t x := by
  obtain ⟨f, hf⟩ := h.exists_map_generic (X.ptOs x) fun y =>
    ((X.ptOs x).specializes_support y).mem_open U.isOpen (by simpa)
  have s' := (hs.map f).eval
  have t' := (ht.map f).eval
  rw [hf, Scheme.pt.eval_ptOs] at s' t'
  exact s'.trans t'.symm

include h in
lemma pt_ext_reads {x y : X.pt A}
    (hx : ∀ t, x.hom t ∈ U) (hy : ∀ t, y.hom t ∈ U)
    (he : ∀ s, X.RegOn U s → ∀ a b, x.Reads s a → y.Reads s b → a = b) :
    x = y := by
  obtain ⟨f, rfl⟩ := h.exists_map_generic x hx
  obtain ⟨g, rfl⟩ := h.exists_map_generic y hy
  congr 1
  exact RingHom.ext fun a => he _ (X.regOn_rawOf U a) _ _
    ((h.generic_reads a).map f) ((h.generic_reads a).map g)

end IsAffineOpen

/-- An affine open with a finite system of algebra generators. The coordinates
are raw functions, and regular on the open. The generation clause is phrased
as equality on that open, i.e. genuine equality of sections. -/
structure AChart (f : X ⟶ Sp R) where
  U : X.Opens
  aff : IsAffineOpen U
  I : Type u
  [finite : Fintype I]
  [dec : DecidableEq I]
  z : I → X.Raw
  reg (i : I) : X.RegOn U (z i)
  gen (s : X.Raw) (hs : X.RegOn U s) : ∃ p : MvPolynomial I R,
    ∀ x ∈ U, eval₂ f.spCoord z p x = s x

attribute [instance] AChart.finite AChart.dec

namespace AChart

variable {f : X ⟶ Sp R} (c : AChart f)

/-- Polynomial as a raw function. -/
@[expose] def eval : MvPolynomial c.I R →+* X.Raw := eval₂Hom f.spCoord c.z

lemma reg_eval (p : MvPolynomial c.I R) : X.RegOn c.U (c.eval p) := by
  change X.RegOn c.U (eval₂ _ _ p)
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact fun _ _ => f.regAt_spCoord _ _
  | add _ _ ih jh => rw [eval₂_add]; exact ih.add jh
  | mul_X _ i ih => rw [eval₂_mul, eval₂_X]; exact ih.mul (c.reg i)

/-- Coordinates on local-ring points. -/
@[expose] def ev [IsLocalRing A] (x : X.pt A) (i : c.I) : A :=
  x.eval (c.z i)

lemma eval_ev [IsLocalRing A] (x : X.pt A) (p : MvPolynomial c.I R) :
    x.eval (c.eval p) = eval₂ (f.pt x).toRingHom (c.ev x) p := by
  change x.eval (eval₂ f.spCoord c.z p) = _
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C, f.eval_spCoord]
  | add _ _ ih jh => rw [eval₂_add, eval₂_add, map_add, ih, jh]
  | mul_X _ i ih => rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, map_mul, ih]; rfl

lemma ev_map [IsLocalRing A] [IsLocalRing B] (x : X.pt A)
    (g : A →+* B) [IsLocalHom g] (i : c.I) :
    c.ev (x.map g) i = g (c.ev x i) :=
  x.eval_map g _

lemma ev_map_of_mem [IsLocalRing A] [IsLocalRing B] {x : X.pt A}
    (hx : x.support ∈ c.U) (g : A →+* B) (i : c.I) :
    c.ev (x.map g) i = g (c.ev x i) :=
  x.eval_map_of_reg g _ (c.reg i _ hx)

lemma exists_eval (s : X.Raw) (hs : X.RegOn c.U s) :
    ∃ p, ∀ x ∈ c.U, c.eval p x = s x :=
  c.gen _ hs

lemma pt_ext_of_reads {x y : X.pt A} (hx : ∀ t, x.hom t ∈ c.U) (hy : ∀ t, y.hom t ∈ c.U)
    (he : f.pt x = f.pt y) (v : c.I → A)
    (vx : ∀ i, x.Reads (c.z i) (v i)) (vy : ∀ i, y.Reads (c.z i) (v i)) : x = y := by
  apply c.aff.pt_ext_reads hx hy
  intro s hs a b ha hb
  obtain ⟨p, hp⟩ := c.gen s hs
  rw [ha.unique ((x.reads_eval₂ f _ _ vx p).congr fun t => hp _ (hx t)),
      hb.unique ((y.reads_eval₂ f _ _ vy p).congr fun t => hp _ (hy t)), he]

lemma pt_ext [IsLocalRing A] {x y : X.pt A} (hx : x.support ∈ c.U) (hy : y.support ∈ c.U)
    (he : f.pt x = f.pt y) (h : c.ev x = c.ev y) : x = y :=
  c.pt_ext_of_reads
    (fun _ => (x.specializes_support _).mem_open c.U.isOpen hx)
    (fun _ => (y.specializes_support _).mem_open c.U.isOpen hy)
    he (c.ev x) (fun i => x.reads_of_reg (c.reg i _ hx))
    (by rw [h]; exact fun i => y.reads_of_reg (c.reg i _ hy))

end AChart

/-! ## Generation and existence -/

namespace AChart

variable (f : X ⟶ Sp R) {U : X.Opens} (h : IsAffineOpen U)
variable {I : Type*} (z : I → X.Raw)

@[expose] def Gen (V : X.Opens) : Prop :=
  ∀ s : X.Raw, X.RegOn V s → ∃ p : MvPolynomial I R,
    ∀ x ∈ V, eval₂ f.spCoord z p x = s x

lemma gen_iff (a : I → Γ(X, U)) (ha : ∀ i, h.genericPt.Reads (z i) (a i)) :
    Gen f z U ↔ Function.Surjective
      (eval₂ (f.pt h.genericPt).toRingHom a) := by
  constructor
  · intro gen b
    obtain ⟨p, hp⟩ := gen _ (X.regOn_rawOf U b)
    exact ⟨p, (h.genericPt.reads_eval₂ f _ _ ha p).unique
      ((h.generic_reads b).congr fun y => (hp _ (h.generic_mem y)).symm)⟩
  · intro gen s hs
    obtain ⟨b, hb⟩ := h.genericPt.exists_reads_of_reg fun y => hs _ (h.generic_mem y)
    obtain ⟨p, rfl⟩ := gen b
    exact ⟨p, h.eq_of_reads (h.genericPt.reads_eval₂ f _ _ ha p) hb⟩

include h in
theorem exists_chart [LocallyOfFiniteType f] : ∃ c : AChart f, c.U = U := by
  classical
  let r := (f.pt h.genericPt).toRingHom
  have hmap : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom r)) := by
    rw [show Spec.map (CommRingCat.ofHom r) = h.fromSpec ≫ f from
      congrArg Scheme.pt.hom (Sp.pt_toRingHom (f.pt h.genericPt))]
    infer_instance
  have hf : RingHom.FiniteType r := HasRingHomProperty.Spec_iff.mp hmap
  let := r.toAlgebra
  obtain ⟨s, F, surj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (show Algebra.FiniteType R Γ(X, U) from hf)
  rw [aeval_unique F] at surj
  let a := F ∘ MvPolynomial.X
  refine ⟨{ U := U, aff := h, I := s, z := fun i => X.rawOf U (a i)
            reg := fun _ => X.regOn_rawOf _ _
            gen := ?_ }, rfl⟩
  exact (gen_iff f h _ a (fun _ => h.generic_reads _)).mpr surj

/-- Lands in an open and has the given base and affine coordinates. -/
structure Plot (V : X.Opens) (x : X.pt A) (r : R →+* A) (a : I → A) : Prop where
  mem (y) : x.hom y ∈ V
  base : (f.pt x).toRingHom = r
  reads (i) : x.Reads (z i) (a i)

/-- Affine lifting property for coordinate functions: if all coordinates are
in the smaller ring the point descends. -/
@[expose] def Descends (V : X.Opens) : Prop :=
  ∀ {C D : Type u} [CommRing C] [CommRing D]
    (i : C →+* D), Function.Injective i →
    ∀ (r : R →+* C) (a : I → C) (x : X.pt D),
      Plot f z V x (i.comp r) (i ∘ a) →
      ∃ y : X.pt C, (∀ t, y.hom t ∈ V) ∧ y.map i = x

variable (reg : ∀ i, X.RegOn U (z i))
include h

lemma Gen.descends (g : Gen f z U) : Descends f z U := by
  intro C D _ _ i hi r a x hp
  obtain ⟨b, rfl⟩ := h.exists_map_generic x hp.mem
  have sub (t : Γ(X, U)) : ∃ c, i c = b t := by
    obtain ⟨p, he⟩ := g _ (X.regOn_rawOf U t)
    refine ⟨eval₂ r a p, ?_⟩
    rw [MvPolynomial.eval₂_comp_left, ← hp.base]
    exact ((h.genericPt.map b).reads_eval₂ f _ _ hp.reads p).unique
      (((h.generic_reads t).map b).congr fun y => (he _ (hp.mem y)).symm)
  choose c hc using sub
  let b' : Γ(X, U) →+* C :=
    { toFun := c
      map_zero' := hi (by rw [hc, map_zero, map_zero])
      map_one' := hi (by rw [hc, map_one, map_one])
      map_add' := fun _ _ => hi (by rw [hc, map_add, map_add, hc, hc])
      map_mul' := fun _ _ => hi (by rw [hc, map_mul, map_mul, hc, hc]) }
  refine ⟨h.genericPt.map b', ?_, ?_⟩
  · exact fun t => h.generic_mem (Sp.map b' t)
  · rw [Scheme.pt.map_map, show i.comp b' = b from RingHom.ext hc]

include reg in
lemma gen_of_descends (g : Descends f z U) : Gen f z U := by
  choose a ha using fun i => h.genericPt.exists_reads_of_reg
    (fun y => reg i _ (h.generic_mem y))
  rw [gen_iff f h z a ha]
  let w := eval₂Hom (f.pt h.genericPt).toRingHom a
  let i := w.range.subtype
  let r := w.rangeRestrict.comp C
  let v := w.rangeRestrict ∘ MvPolynomial.X
  have hp : Plot f z U h.genericPt (i.comp r) (i ∘ v) := by
    refine ⟨h.generic_mem, RingHom.ext fun t => ?_, fun j => ?_⟩
    · exact (eval₂_C ..).symm
    · rw [show (i ∘ v) j = a j from eval₂_X ..]
      exact ha j
  obtain ⟨y, hy, e⟩ := g i Subtype.val_injective r v h.genericPt hp
  intro t
  obtain ⟨c, hc⟩ := y.exists_reads_of_reg
    (fun s => X.regOn_rawOf U t _ (hy s))
  have d := hc.map i
  rw [e] at d
  exact show t ∈ w.range from d.unique (h.generic_reads t) ▸ c.property

omit h

variable {f z}

lemma Plot.of_map {x : X.pt A} {r : R →+* A} {a : I → A}
    (reg : ∀ i, X.RegOn U (z i)) (g : A →+* B) (hg : Function.Injective g)
    (hx : ∀ t, x.hom t ∈ U)
    (hp : Plot f z U (x.map g) (g.comp r) (g ∘ a)) :
    Plot f z U x r a := by
  refine ⟨hx, ?_, fun i => ?_⟩
  · have he := hp.base
    rw [Scheme.pt.pt_map, Sp.toRingHom_map] at he
    exact RingHom.ext fun t => hg (RingHom.congr_fun he t)
  · obtain ⟨c, hc⟩ := x.exists_reads_of_reg (fun t => reg i _ (hx t))
    rwa [← hg ((hc.map g).unique (hp.reads i))]

/-- Lift preserving coordinates. -/
lemma lift (c : AChart f) (i : A →+* B) (hi : Function.Injective i)
    (r : R →+* A) (a : c.I → A) (x : X.pt B)
    (hp : Plot f c.z c.U x (i.comp r) (i ∘ a)) :
    ∃ y, Plot f c.z c.U y r a ∧ y.map i = x := by
  obtain ⟨y, hy, rfl⟩ := Gen.descends f c.aff c.z c.gen i hi r a x hp
  exact ⟨y, Plot.of_map c.reg i hi hy hp, rfl⟩

section Pullback

open CategoryTheory.Limits

variable {S : Type u} [CommRing S] {g : Y ⟶ Sp S}
  {i : Y ⟶ X} {b : Sp S ⟶ Sp R}

lemma pullback_aff (c : AChart f) (pb : IsPullback i g f b) :
    IsAffineOpen (i ⁻¹ᵁ c.U) := by
  have : IsAffineHom i :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) pb.flip (by infer_instance)
  exact c.aff.preimage _

lemma pullback_descends (c : AChart f) (pb : IsPullback i g f b) :
    Descends g (fun j => i.rawMap (c.z j)) (i ⁻¹ᵁ c.U) := by
  intro C D _ _ e he r a y hy
  have hey : (Sp.pt r).map e = g.pt y := by
    apply Sp.ptEquiv.injective
    change ((Sp.pt r).map e).toRingHom = (g.pt y).toRingHom
    rw [hy.base, Sp.toRingHom_map, Sp.toRingHom_pt]
  obtain ⟨x, hx, hx'⟩ := c.lift e he (b.pt (Sp.pt r)).toRingHom a (i.pt y)
    { mem := hy.mem
      base := by
        rw [← Scheme.pt.pt_comp, pb.w, Scheme.pt.pt_comp, ← hey,
          Scheme.pt.pt_map, Sp.toRingHom_map]
      reads := fun j => (y.reads_pt_iff ..).mpr (hy.reads j) }
  have hw : x.hom ≫ f = (Sp.pt r).hom ≫ b :=
    congrArg Scheme.pt.hom
      (show f.pt x = b.pt (Sp.pt r) from Sp.ptEquiv.injective hx.base)
  let y' : Y.pt C := ⟨pb.lift _ _ hw⟩
  have e₁ : i.pt y' = x := Scheme.pt.ext (pb.lift_fst ..)
  have e₂ : g.pt y' = Sp.pt r := Scheme.pt.ext (pb.lift_snd ..)
  refine ⟨y', fun t => ?_, ?_⟩
  · change (i.pt y').hom t ∈ c.U
    rw [e₁]
    exact hx.mem t
  · have d : i.pt (y'.map e) = i.pt y := by rw [Scheme.pt.pt_map, e₁]; exact hx'
    have d' : g.pt (y'.map e) = g.pt y := by rw [Scheme.pt.pt_map, e₂]; exact hey
    exact Scheme.pt.ext
      (pb.hom_ext (congrArg Scheme.pt.hom d) (congrArg Scheme.pt.hom d'))

/-- Pulling back along any base change. -/
@[expose] def pullback (c : AChart f) (pb : IsPullback i g f b) : AChart g where
  U := i ⁻¹ᵁ c.U
  aff := pullback_aff c pb
  I := c.I
  z j := i.rawMap (c.z j)
  reg j := (c.reg j).map i
  gen := gen_of_descends g (pullback_aff c pb) _ (fun j => (c.reg j).map i)
    (pullback_descends c pb)

lemma pullback_ev [IsLocalRing A] (c : AChart f) (pb : IsPullback i g f b) (y : Y.pt A) :
    (c.pullback pb).ev y = c.ev (i.pt y) :=
  funext fun _ => (y.eval_pt ..).symm

end Pullback

end AChart

/-! ## Localization -/

namespace Scheme

open Filter

/-- Pointwise inverse, zero at nonunits. -/
@[expose] def rinv (X : Scheme.{u}) (s : X.Raw) : X.Raw :=
  fun x => Ring.inverse (s x)

lemma mul_rinv {s : X.Raw} {x : X} (hu : IsUnit (s x)) :
    s x * X.rinv s x = 1 :=
  Ring.mul_inverse_cancel _ hu

lemma RegAt.rinv {s : X.Raw} {x : X} (hs : X.RegAt x s) (u : IsUnit (s x)) :
    X.RegAt x (X.rinv s) := by
  refine RegAt.of_mul ((X.regAt_one x).congr ?_) hs u
  filter_upwards [hs.eventually_isUnit u] with y hy
  exact (mul_rinv hy).symm

lemma pt.Reads.mul {x : X.pt A} {s t : X.Raw} {a b : A}
    (h : x.Reads s a) (h' : x.Reads t b) :
    x.Reads (s * t) (a * b) := by
  rw [Reads, map_mul, h, h', map_mul]

lemma pt.Reads.mul_inv {x : X.pt A} {s : X.Raw} {a b : A}
    (h : x.Reads s a) (h' : x.Reads (X.rinv s) b) (u : ∀ t, IsUnit (s (x.hom t))) :
    a * b = 1 :=
  (h.mul h').unique
    ((show x.Reads 1 1 by rw [Reads, map_one, map_one]).congr fun t => (mul_rinv (u t)).symm)

lemma pt.Reads.isUnit {x : X.pt A} {s : X.Raw} {a : A}
    (h : x.Reads s a) (u : IsUnit a) (t : Sp A) : IsUnit (s (x.hom t)) := by
  rw [← x.hom.isUnit_rawMap s t, h, Sp.raw_apply]
  exact u.map _

lemma pt.eval_rinv {K : Type u} [Field K] (x : X.pt K) (s : X.Raw) :
    x.eval (X.rinv s) = (x.eval s)⁻¹ := by
  by_cases h : IsUnit (s x.support)
  · exact eq_inv_of_mul_eq_one_right
      (by rw [eval_def, eval_def, ← map_mul, mul_rinv h, map_one])
  · have e : x.eval s = 0 := not_ne_iff.mp fun hn =>
      h ((isUnit_map_iff x.evalOs _).mp (isUnit_iff_ne_zero.mpr hn))
    rw [e, inv_zero, eval_def, rinv]
    rw [Ring.inverse_non_unit _ h, map_zero]

end Scheme

namespace AChart

variable {f : X ⟶ Sp R} (c : AChart f)

lemma principal_descends (s : X.Raw) (hs : X.RegOn c.U s) :
    Descends f (Option.elim · (X.rinv s) c.z) (c.U ⊓ X.unitOpen s) := by
  intro C D _ _ i hi r a x hx
  obtain ⟨y, hy, rfl⟩ := c.lift i hi r (a ∘ some) x
    ⟨fun t => (hx.mem t).1, hx.base, fun j => hx.reads (some j)⟩
  obtain ⟨v, hv⟩ := y.exists_reads_of_reg fun t => hs _ (hy.mem t)
  have he : v * a none = 1 := hi (by
    rw [map_mul, map_one]
    exact (hv.map i).mul_inv (hx.reads none)
      fun t => Scheme.isUnit_of_mem_unitOpen (hx.mem t).2)
  exact ⟨y, fun t =>
    ⟨hy.mem t, (hs _ (hy.mem t)).mem_unitOpen.mpr
      (hv.isUnit (isUnit_iff_exists_inv.mpr ⟨_, he⟩) t)⟩, rfl⟩

lemma principal_aff (s : X.Raw) (hs : X.RegOn c.U s) :
    IsAffineOpen (c.U ⊓ X.unitOpen s) := by
  rw [hs.unitOpen_eq]
  exact c.aff.basicOpen _

/-- Localize and add the inverse as a coordinate. -/
@[expose] def principal (s : X.Raw) (hs : X.RegOn c.U s) : AChart f :=
  let reg : ∀ j, X.RegOn (c.U ⊓ X.unitOpen s : X.Opens) (Option.elim j (X.rinv s) c.z) := by
    rintro (_|j) t ht
    · exact (hs _ ht.1).rinv (Scheme.isUnit_of_mem_unitOpen ht.2)
    · exact c.reg j _ ht.1
  { U := c.U ⊓ X.unitOpen s
    aff := c.principal_aff s hs
    I := Option c.I
    z := (Option.elim · (X.rinv s) c.z)
    reg := reg
    gen := gen_of_descends f (c.principal_aff s hs) _ reg (c.principal_descends s hs) }

variable {J : Type u}

lemma more_descends (t : J → X.Raw) :
    Descends f (Sum.elim c.z t) c.U := by
  intro C D _ _ i hi r a x hx
  exact Gen.descends f c.aff c.z c.gen i hi r (a ∘ Sum.inl) x
    ⟨hx.mem, hx.base, fun j => hx.reads (.inl j)⟩

/-- Add more coordinates to an affine chart. -/
@[expose] def more [DecidableEq J] [Fintype J] (t : J → X.Raw) (ht : ∀ j, X.RegOn c.U (t j)) :
    AChart f :=
  let reg : ∀ j, X.RegOn c.U (Sum.elim c.z t j) := by
    rintro (i|j)
    · exact c.reg i
    · exact ht j
  { U := c.U
    aff := c.aff
    I := c.I ⊕ J
    z := Sum.elim c.z t
    reg := reg
    gen := gen_of_descends f c.aff _ reg (c.more_descends t) }

lemma scale_gen (a : R) (ha : IsUnit a) :
    Gen f (fun i => f.spCoord a * c.z i) c.U := by
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv'.mp ha
  intro s hs
  obtain ⟨p, hp⟩ := c.gen s hs
  refine ⟨eval₂ C (fun i => C b * MvPolynomial.X i) p, ?_⟩
  suffices eval₂ f.spCoord (fun i => f.spCoord a * c.z i)
      (eval₂ C (fun i => C b * MvPolynomial.X i) p) = eval₂ f.spCoord c.z p from this ▸ hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add _ _ ih jh => rw [eval₂_add, eval₂_add, eval₂_add, ih, jh]
  | mul_X _ i ih =>
    rw [eval₂_mul, eval₂_mul, eval₂_mul, ih, eval₂_X, eval₂_mul, eval₂_C, eval₂_X,
      ← mul_assoc (f.spCoord b), ← map_mul, hb, map_one, one_mul, eval₂_X]

/-- Scale coordinates by a unit. -/
@[expose] def scale (a : R) (ha : IsUnit a) : AChart f where
  U := c.U
  aff := c.aff
  I := c.I
  z i := f.spCoord a * c.z i
  reg i _ hx := (f.regAt_spCoord _ _).mul (c.reg i _ hx)
  gen := c.scale_gen a ha

lemma scale_ev [IsLocalRing A] (x : X.pt A) (a : R) (ha : IsUnit a) (i : c.I) :
    (c.scale a ha).ev x i = (f.pt x).toRingHom a * c.ev x i := by
  change x.eval (_ * _) = _
  rw [map_mul, f.eval_spCoord]
  rfl

/-! ## Local presentation -/

open Filter Topology

lemma exists_eval_fraction {x : X} (hx : x ∈ c.U) (a : X.Os x) :
    ∃ p q, IsUnit (c.eval q x) ∧ a * c.eval q x = c.eval p x := by
  let := (X.germOs c.U x hx).toAlgebra
  let P := (c.aff.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  have : IsLocalization P (X.Os x) := c.aff.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨s, t⟩, he⟩ := IsLocalization.surj P a
  obtain ⟨p, hp⟩ := c.exists_eval _ (X.regOn_rawOf c.U s)
  obtain ⟨q, hq⟩ := c.exists_eval _ (X.regOn_rawOf c.U t)
  refine ⟨p, q, ?_⟩
  rw [hq x hx, hp x hx, X.rawOf_apply _ hx, X.rawOf_apply _ hx]
  exact ⟨IsLocalization.map_units _ t, he⟩

lemma exists_eval_fraction_eventually {x : X} (hx : x ∈ c.U)
    (s : X.Raw) (hs : X.RegAt x s) :
    ∃ p q, ∀ᶠ y in 𝓝 x, IsUnit (c.eval q y) ∧ s y * c.eval q y = c.eval p y := by
  obtain ⟨p, q, hu, he⟩ := c.exists_eval_fraction hx (s x)
  have hq := c.reg_eval q _ hx
  exact ⟨p, q, (hq.eventually_isUnit hu).and
    ((hs.mul hq).eventuallyEq (c.reg_eval p _ hx) he)⟩

lemma exists_eval_unitOpen {x : X} (hx : x ∈ c.U)
    (V : X.Opens) (hy : x ∈ V) :
    ∃ p, x ∈ X.unitOpen (c.eval p) ∧
      c.U ⊓ X.unitOpen (c.eval p) ≤ V := by
  obtain ⟨s, hs, h⟩ := c.aff.exists_basicOpen_le ⟨x, hy⟩ hx
  obtain ⟨p, hp⟩ := c.exists_eval _ (X.regOn_rawOf c.U s)
  have e : c.U ⊓ X.unitOpen (c.eval p) = X.basicOpen s := by
    rw [Scheme.unitOpen_congr hp, Scheme.unitOpen_rawOf,
      inf_eq_right.mpr (X.basicOpen_le s)]
  exact ⟨p, (show x ∈ c.U ⊓ X.unitOpen (c.eval p) by rw [e]; exact h).2,
    e.le.trans hs⟩

end AChart
end AlgebraicGeometry
