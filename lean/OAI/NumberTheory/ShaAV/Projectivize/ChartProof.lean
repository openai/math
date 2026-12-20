module

public import OAI.NumberTheory.ShaAV.Projectivize.ChartBridge
import OAI.NumberTheory.ShaAV.Statement.Spec
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option backward.isDefEq.respectTransparency false

/-!
# Extraction of one-chart data on geometric points

Given an abelian variety over a subfield (or more generally a field mapping
into ℂ), we realize the `Chart` axioms on the group of complex points.
We test the Zariski topology by plots from affine schemes, i.e. we define
opens on points by saying they pull back to opens on each affine plot. A
scheme argument relates this testing to the topology on closed points of a
fiber product. In particular we derive the consequence of properness needed
for the chart projection axiom this way.

Chart coordinates come from any nonempty affine open. Pulling back the patch
along a plot through a chart point gives a lift after inverting a suitable
function: hence the coordinates are locally rational on the plot. Apply this
to a suitable universal plot to obtain local addition formulas.
-/

noncomputable section
namespace SAV.Projectivize.Test

open AlgebraicGeometry CategoryTheory Limits
open Set MvPolynomial

variable {k : Type} [Field k] [Algebra k ℂ]
variable {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable (A : AbVar k)

variable {X Y : Over (Spec (.of k))}

/-- Image in the underlying scheme. -/
def spot (x : spec k ℂ ⟶ X) : X.left :=
  x.left (IsLocalRing.closedPoint ℂ)

lemma spot_comp (x : spec k ℂ ⟶ X) (f : X ⟶ Y) :
    spot (x ≫ f) = f.left (spot x) :=
  rfl

def D (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R] (r : R) :
    Set (spec k R).left :=
  (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R))

lemma spot_mem_D (p : R →ₐ[k] ℂ) (r : R) :
    spot (specMap p) ∈ D k r ↔ p r ≠ 0 := by
  change p r ∉ IsLocalRing.maximalIdeal ℂ ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

lemma refine_open (p : R →ₐ[k] ℂ) (U : Set (spec k R).left) (hU : IsOpen U)
    (hp : spot (specMap p) ∈ U) :
    ∃ r : R, p r ≠ 0 ∧ D k r ⊆ U := by
  obtain ⟨-, ⟨r, rfl⟩, hr, h⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
  exact ⟨r, (spot_mem_D _ _).mp hr, h⟩

lemma lift_spot (i : spec k R ⟶ X) [IsOpenImmersion i.left]
    (x : spec k ℂ ⟶ X) (hx : spot x ∈ Set.range i.left) :
    ∃ p : R →ₐ[k] ℂ, specMap p ≫ i = x := by
  apply lift_spec_patch
  rintro _ ⟨b, rfl⟩
  have hb : b = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
  subst b
  exact hx

/-- Openness among good points from testing on affine plots. -/
lemma open_of_testing (G S : (spec k ℂ ⟶ X) → Prop)
    (h : ∀ (R : Type) [CommRing R] [Algebra k R]
      (x : spec k R ⟶ X) (p : R →ₐ[k] ℂ),
      G (specMap p ≫ x) → S (specMap p ≫ x) →
        ∃ r, p r ≠ 0 ∧ ∀ q : R →ₐ[k] ℂ, q r ≠ 0 → G (specMap q ≫ x) → S (specMap q ≫ x)) :
    ∃ U : Set X.left, IsOpen U ∧ ∀ x, G x → (spot x ∈ U ↔ S x) := by
  let L : Set X.left := {a | ∀ x, spot x = a → G x → S x}
  refine ⟨interior L, isOpen_interior, fun x hg =>
    ⟨fun ha => (show spot x ∈ L from interior_subset ha) x rfl hg, fun hs => ?_⟩⟩
  obtain ⟨R, _, _, i, _, hi⟩ := exists_spec_patch (spot x)
  obtain ⟨p, rfl⟩ := lift_spot i x hi
  obtain ⟨r, hp, hr⟩ := h R i p hg hs
  have ho : IsOpen (i.left '' D k r) :=
    i.left.isOpenEmbedding.isOpenMap _ PrimeSpectrum.isOpen_basicOpen
  refine interior_maximal ?_ ho ⟨_, (spot_mem_D p r).mpr hp, (spot_comp _ _).symm⟩
  rintro _ ⟨a, ha, rfl⟩ y hy
  obtain ⟨q, rfl⟩ := lift_spot i y ⟨a, hy.symm⟩
  rw [spot_comp] at hy
  obtain rfl := i.left.isOpenEmbedding.injective hy
  exact hr q ((spot_mem_D _ _).mp ha)

lemma exists_spot (f : X ⟶ spec k ℂ) [hf : LocallyOfFiniteType f.left]
    (S : Set X.left) (hs : IsLocallyClosed S) (hne : S.Nonempty) :
    ∃ x : spec k ℂ ⟶ X, x ≫ f = 𝟙 _ ∧ spot x ∈ S := by
  letI : JacobsonSpace (spec k ℂ).left := inferInstanceAs (JacobsonSpace (Spec (.of ℂ)))
  have := LocallyOfFiniteType.jacobsonSpace f.left
  obtain ⟨p, hp, hc⟩ := nonempty_inter_closedPoints hne hs
  obtain ⟨⟨x, hx⟩, he⟩ := (@pointEquivClosedPoint _ ℂ _ _ f.left hf).surjective ⟨p, hc⟩
  let y : (spec k ℂ).left ⟶ X.left := x
  have hy : y ≫ f.left = 𝟙 _ := hx
  have hw : y ≫ X.hom = (spec k ℂ).hom := by
    rw [← f.w, ← Category.assoc, hy, Category.id_comp]
  refine ⟨Over.homMk y hw, ?_, ?_⟩
  · ext1; exact hx
  · have hy : spot (Over.homMk y hw) = p := congrArg Subtype.val he
    rwa [hy]

lemma closed_spot (f : X ⟶ spec k ℂ) [hf : LocallyOfFiniteType f.left]
    (x : spec k ℂ ⟶ X) (hx : x ≫ f = 𝟙 _) :
    IsClosed ({spot x} : Set X.left) :=
  (@pointEquivClosedPoint _ ℂ _ _ f.left hf ⟨x.left, congrArg Over.Hom.left hx⟩).property

lemma ext_spot (f : X ⟶ spec k ℂ) [hf : LocallyOfFiniteType f.left]
    (x y : spec k ℂ ⟶ X) (hx : x ≫ f = 𝟙 _) (hy : y ≫ f = 𝟙 _)
    (h : spot x = spot y) : x = y := by
  ext1
  exact @ext_of_apply_closedPoint_eq _ ℂ _ _ _ _ f.left hf (congrArg Over.Hom.left hx)
    (congrArg Over.Hom.left hy) h

/-! ### Varieties times affine test objects -/

open MonoidalCategory CartesianMonoidalCategory

variable {B : Type} [CommRing B] [Algebra k B]

/-- Compatibility with a choice of constants. -/
def Based (c : ℂ →ₐ[k] B) (p : B →ₐ[k] ℂ) : Prop :=
  p.comp c = AlgHom.id k ℂ

/-- Plot test for openness on the product with an affine parameter scheme. -/
def OpenTest (c : ℂ →ₐ[k] B) (S : A.Point ℂ → (B →ₐ[k] ℂ) → Prop) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (x : A.Point R) (u : B →ₐ[k] R)
    (p : R →ₐ[k] ℂ), Based (u.comp c) p → S (A.map p x) (p.comp u) →
      ∃ r : R, p r ≠ 0 ∧ ∀ q : R →ₐ[k] ℂ, q r ≠ 0 → Based (u.comp c) q →
        S (A.map q x) (q.comp u)

abbrev Pair (B : Type) [CommRing B] [Algebra k B] :=
  A.sch ⊗ spec k B

def pack (x : A.Point R) (u : B →ₐ[k] R) : spec k R ⟶ Pair A B :=
  CartesianMonoidalCategory.lift (Additive.toMul x) (specMap u)

omit [Algebra k ℂ] in
lemma pack_fst (x : A.Point R) (u : B →ₐ[k] R) :
    pack A x u ≫ fst _ _ = Additive.toMul x :=
  lift_fst ..

omit [Algebra k ℂ] in
lemma pack_snd (x : A.Point R) (u : B →ₐ[k] R) :
    pack A x u ≫ snd _ _ = specMap u :=
  lift_snd ..

omit [Algebra k ℂ] in
lemma pack_inj {x y : A.Point R} {u v : B →ₐ[k] R}
    (h : pack A x u = pack A y v) : x = y ∧ u = v := by
  constructor
  · change Additive.toMul x = Additive.toMul y
    rw [← pack_fst A x u, ← pack_fst A y v, h]
  · apply specMap_injective
    rw [← pack_snd A x u, ← pack_snd A y v, h]

omit [Algebra k ℂ] in
lemma exists_pack (y : spec k R ⟶ Pair A B) :
    ∃ x u, pack A x u = y := by
  obtain ⟨u, hu⟩ := specMap_surjective (y ≫ snd _ _)
  refine ⟨Additive.ofMul (y ≫ fst _ _), u, hom_ext _ _ (pack_fst ..) ?_⟩
  rw [pack_snd, hu]

omit [Algebra k ℂ] in
lemma comp_pack (x : A.Point R) (u : B →ₐ[k] R) (p : R →ₐ[k] S) :
    specMap p ≫ pack A x u = pack A (A.map p x) (p.comp u) := by
  apply hom_ext
  · rw [Category.assoc, pack_fst, pack_fst]; rfl
  · rw [Category.assoc, pack_snd, pack_snd, specMap_comp]

def toBase (c : ℂ →ₐ[k] B) : Pair A B ⟶ spec k ℂ :=
  snd _ _ ≫ specMap c

lemma based_iff (c : ℂ →ₐ[k] B) (u : B →ₐ[k] ℂ) :
    Based c u ↔ specMap u ≫ specMap c = 𝟙 _ := by
  rw [Based, ← specMap_comp, ← specMap_id, specMap_injective.eq_iff]

lemma pack_toBase (c : ℂ →ₐ[k] B) (x : A.Point ℂ) (u : B →ₐ[k] ℂ) :
    pack A x u ≫ toBase A c = 𝟙 _ ↔ Based c u := by
  rw [toBase, ← Category.assoc, pack_snd, based_iff]

omit [Algebra k ℂ] in
lemma proper_snd :
    IsProper (snd A.sch (spec k B)).left :=
  inferInstanceAs (IsProper (pullback.snd A.sch.hom (spec k B).hom))

lemma lft_toBase (c : ℂ →ₐ[k] B)
    (hc : LocallyOfFiniteType (specMap c).left) :
    LocallyOfFiniteType (toBase A c).left := by
  have := proper_snd (B := B) A
  change LocallyOfFiniteType ((snd A.sch (spec k B)).left ≫ (specMap c).left)
  infer_instance

lemma exists_pair
    (c : ℂ →ₐ[k] B) (hc : LocallyOfFiniteType (specMap c).left)
    (U : Set (Pair A B).left) (hu : IsLocallyClosed U) (hne : U.Nonempty) :
    ∃ x u, Based c u ∧ spot (pack A x u) ∈ U := by
  have := lft_toBase A c hc
  obtain ⟨a, ha, hm⟩ := exists_spot (toBase A c) U hu hne
  obtain ⟨x, u, rfl⟩ := exists_pack A a
  exact ⟨x, u, (pack_toBase ..).mp ha, hm⟩

/-- Convert the plot test to an open of the fiber product via
`open_of_testing` on the total scheme. The good points are those compatible
with our map to `Spec ℂ`. -/
lemma open_pair
    (c : ℂ →ₐ[k] B) (S : A.Point ℂ → (B →ₐ[k] ℂ) → Prop)
    (hs : OpenTest A c S) :
    ∃ U : Set (Pair A B).left, IsOpen U ∧
      ∀ x u, Based c u → (spot (pack A x u) ∈ U ↔ S x u) := by
  let G : (spec k ℂ ⟶ Pair A B) → Prop := fun a => a ≫ toBase A c = 𝟙 _
  let P : (spec k ℂ ⟶ Pair A B) → Prop := fun a => ∃ x u, pack A x u = a ∧ S x u
  have hP x u : P (pack A x u) ↔ S x u := by
    constructor
    · rintro ⟨y, v, h, h'⟩
      obtain ⟨rfl, rfl⟩ := pack_inj A h
      exact h'
    · exact fun h => ⟨_, _, rfl, h⟩
  obtain ⟨U, ho, hU⟩ := open_of_testing G P (by
    intro R _ _ a p
    obtain ⟨x, u, rfl⟩ := exists_pack A a
    dsimp only [G]
    simp only [comp_pack, pack_toBase, hP]
    exact hs R x u p)
  exact ⟨U, ho, fun x u hu =>
    (hU _ ((pack_toBase A c x u).mpr hu)).trans (hP _ _)⟩

/-- If a tested open covers the points of a fiber, it covers all points of
all fibers in some neighborhood. Indeed apply properness to the projection
of the complement of the open in `open_pair`. Over a closed point it suffices
to check inclusion of closed points of the fiber, and those match the points
we test since ℂ is algebraically closed. -/
lemma image_pair (c : ℂ →ₐ[k] B) (hc : LocallyOfFiniteType (specMap c).left)
    (S : A.Point ℂ → (B →ₐ[k] ℂ) → Prop) (hs : OpenTest A c S)
    (u : B →ₐ[k] ℂ) (hu : Based c u) (hy : ∀ x, S x u) :
    ∃ b : B, u b ≠ 0 ∧
      ∀ v : B →ₐ[k] ℂ, v b ≠ 0 → Based c v → ∀ x, S x v := by
  obtain ⟨U, ho, hU⟩ := open_pair A c S hs
  have := proper_snd (B := B) A
  let f := snd A.sch (spec k B)
  have hv : IsOpen (f.left '' Uᶜ)ᶜ :=
    (f.left.isClosedMap _ ho.isClosed_compl).isOpen_compl
  have hy' : spot (specMap u) ∈ (f.left '' Uᶜ)ᶜ := by
    rintro ⟨a, ha, he⟩
    have hcl := closed_spot (specMap c) _ ((based_iff c u).mp hu)
    obtain ⟨x, v, hv, hm, hx⟩ := exists_pair A c hc _
      (ho.isClosed_compl.inter (hcl.preimage f.left.continuous)).isLocallyClosed
      ⟨a, ha, he⟩
    change f.left (spot (pack A x v)) = _ at hx
    rw [← spot_comp, pack_snd] at hx
    obtain rfl := specMap_injective (ext_spot _ _ _
      ((based_iff c v).mp hv) ((based_iff c u).mp hu) hx)
    exact hm ((hU _ _ hv).mpr (hy x))
  obtain ⟨b, hb, h⟩ := refine_open u _ hv hy'
  refine ⟨b, hb, fun v hv hv' x => (hU _ _ hv').mp ?_⟩
  by_contra he
  refine h ((spot_mem_D _ _).mpr hv) ⟨_, he, ?_⟩
  rw [← spot_comp, pack_snd]

/-- Use plot tests to define the topology on points. -/
local instance zariski : TopologicalSpace (A.Point ℂ) where
  IsOpen S := OpenTest A (AlgHom.id _ _) (fun x _ => x ∈ S)
  isOpen_univ := by
    intros R _ _ x u p hp _
    exact ⟨1, by simp, fun _ _ _ => trivial⟩
  isOpen_inter := by
    rintro U V hu hv R _ _ x u p hp ⟨hx, hy⟩
    obtain ⟨r, hr, hr'⟩ := hu R x u p hp hx
    obtain ⟨s, hs, hs'⟩ := hv R x u p hp hy
    refine ⟨r * s, by rw [map_mul]; exact mul_ne_zero hr hs, ?_⟩
    intro q hq hq'
    rw [map_mul, mul_ne_zero_iff] at hq
    exact ⟨hr' q hq.1 hq', hs' q hq.2 hq'⟩
  isOpen_sUnion := by
    rintro S h R _ _ x u p hp ⟨T, hT, hm⟩
    obtain ⟨r, hr, hr'⟩ := h T hT R x u p hp hm
    exact ⟨r, hr, fun q hq hq' => ⟨T, hT, hr' q hq hq'⟩⟩

lemma integral_pair : AlgebraicGeometry.IsIntegral (Pair A ℂ).left := by
  let g : Spec (.of ℂ) ⟶ Spec (.of k) := (spec k ℂ).hom
  exact GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback A.sch.hom g)

lemma irred : IrreducibleSpace (A.Point ℂ) := by
  let c := AlgHom.id k ℂ
  have hc : Based c c := rfl
  have hc' : LocallyOfFiniteType (specMap c).left := by
    rw [specMap_id]
    change LocallyOfFiniteType (𝟙 _)
    infer_instance
  rw [irreducibleSpace_def]
  refine ⟨⟨0, trivial⟩, ?_⟩
  rintro S T hS hT ⟨x, _, hx⟩ ⟨y, _, hy⟩
  obtain ⟨U, hoU, hU⟩ := open_pair A c (fun x _ => x ∈ S) hS
  obtain ⟨V, hoV, hV⟩ := open_pair A c (fun x _ => x ∈ T) hT
  have := integral_pair A
  have hne := nonempty_preirreducible_inter hoU hoV
    ⟨_, (hU _ _ hc).mpr hx⟩ ⟨_, (hV _ _ hc).mpr hy⟩
  obtain ⟨z, u, hu, hzU, hzV⟩ :=
    exists_pair A c hc' (U ∩ V) (hoU.inter hoV).isLocallyClosed hne
  exact ⟨z, trivial, (hU _ _ hu).mp hzU, (hV _ _ hu).mp hzV⟩

lemma map_const (x : A.Point ℂ) {u : ℂ →ₐ[k] R} {p : R →ₐ[k] ℂ} (hp : Based u p) :
    A.map p (A.map u x) = x := by
  rw [← A.map_comp, hp, A.map_id]

lemma continuous_sub_left (a : A.Point ℂ) : Continuous (fun x => a - x) := by
  rw [continuous_def]
  intro S hS
  change OpenTest A (AlgHom.id k ℂ) (fun x _ => x ∈ S) at hS
  change OpenTest A (AlgHom.id k ℂ) (fun x _ => a - x ∈ S)
  intro R _ _ x u p hp hx
  obtain ⟨r, hr, h⟩ := hS R (A.map u a - x) u p hp (by
    rw [map_sub, map_const A (u := u) _ hp]
    exact hx)
  refine ⟨r, hr, fun q hq hq' => ?_⟩
  specialize h q hq hq'
  rwa [map_sub, map_const A (u := u) _ hq'] at h

/-! ### Local rationality on a plot -/

/-- A function on the based points of a plot is rational on a principal
neighborhood contained in `S`. -/
def Reg (u : ℂ →ₐ[k] R) (p : R →ₐ[k] ℂ)
    (S : (R →ₐ[k] ℂ) → Prop) (f : (R →ₐ[k] ℂ) → ℂ) : Prop :=
  ∃ n d : R, p d ≠ 0 ∧ ∀ q : R →ₐ[k] ℂ, Based u q → q d ≠ 0 →
    S q ∧ f q = q n / q d

section Reg
variable {u : ℂ →ₐ[k] R} {p : R →ₐ[k] ℂ} {P : (R →ₐ[k] ℂ) → Prop}
variable {f g : (R →ₐ[k] ℂ) → ℂ}

lemma Reg.add (h : Reg u p P f) (h' : Reg u p P g) :
    Reg u p P (fun q => f q + g q) := by
  obtain ⟨a, b, hb, h⟩ := h
  obtain ⟨c, d, hd, h'⟩ := h'
  refine ⟨a * d + b * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, fun q hq hbd => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hbd
  obtain ⟨hm, he⟩ := h q hq hbd.1
  refine ⟨hm, ?_⟩
  dsimp only
  rw [he, (h' q hq hbd.2).2, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hbd.1 hbd.2]

lemma Reg.mul (h : Reg u p P f) (h' : Reg u p P g) :
    Reg u p P (fun q => f q * g q) := by
  obtain ⟨a, b, hb, h⟩ := h
  obtain ⟨c, d, hd, h'⟩ := h'
  refine ⟨a * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, fun q hq hbd => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hbd
  obtain ⟨hm, he⟩ := h q hq hbd.1
  refine ⟨hm, ?_⟩
  dsimp only
  rw [he, (h' q hq hbd.2).2, map_mul, map_mul, div_mul_div_comm]

lemma Reg.query (h : Reg u p P f) (r : R) :
    Reg u p P (fun q => q r) := by
  obtain ⟨_, d, hd, h⟩ := h
  refine ⟨r * d, d, hd, fun q hq hqd => ⟨(h q hq hqd).1, ?_⟩⟩
  rw [map_mul, mul_div_cancel_right₀ _ hqd]

lemma Reg.const (h : Reg u p P f) (c : ℂ) : Reg u p P (fun _ => c) := by
  obtain ⟨n, d, hd, h'⟩ := h.query (u c)
  refine ⟨n, d, hd, fun q hq hqd => ?_⟩
  obtain ⟨hm, he⟩ := h' q hq hqd
  have he' : q (u c) = c := DFunLike.congr_fun hq c
  exact ⟨hm, he'.symm.trans he⟩

lemma Reg.eval {ι : Type} (h : Reg u p P f) {z : (R →ₐ[k] ℂ) → ι → ℂ}
    (hz : ∀ i, Reg u p P (fun q => z q i)) (w : MvPolynomial ι ℂ) :
    Reg u p P (fun q => eval (z q) w) := by
  induction w using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact h.const c
  | add _ _ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂
  | mul_X _ i hi =>
    simp only [map_mul, eval_X]
    exact hi.mul (hz i)

lemma Reg.principal (h : Reg u p P f) (hp : Based u p) (hne : f p ≠ 0) :
    ∃ r : R, p r ≠ 0 ∧ ∀ q : R →ₐ[k] ℂ, q r ≠ 0 → Based u q → P q ∧ f q ≠ 0 := by
  obtain ⟨n, d, hd, h⟩ := h
  rw [(h _ hp hd).2, div_ne_zero_iff] at hne
  refine ⟨n * d, by rwa [map_mul, mul_ne_zero_iff], fun q hqd hq => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hqd
  obtain ⟨hm, he⟩ := h _ hq hqd.2
  refine ⟨hm, ?_⟩
  rwa [he, div_ne_zero_iff]

end Reg

def loc (r : R) : R →ₐ[k] Localization.Away r :=
  IsScalarTower.toAlgHom _ _ _

omit [Algebra k ℂ] in
lemma loc_mem (r : R) (b : PrimeSpectrum (Localization.Away r)) :
    (specMap (loc (k := k) r)).left b ∈ D k r := by
  intro h
  change algebraMap R (Localization.Away r) r ∈ b.asIdeal at h
  exact b.isPrime.ne_top (b.asIdeal.eq_top_of_isUnit_mem h
    (IsLocalization.Away.algebraMap_isUnit _))

lemma exists_loc (r : R) (p : R →ₐ[k] ℂ) (hp : p r ≠ 0) :
    ∃ q : Localization.Away r →ₐ[k] ℂ, q.comp (loc r) = p := by
  have h : ∀ y : Submonoid.powers r, IsUnit (p y) := by
    rintro ⟨_, n, rfl⟩
    change IsUnit (p (r ^ n))
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hp).pow n
  refine ⟨IsLocalization.liftAlgHom h, ?_⟩
  ext x
  exact IsLocalization.lift_eq (g := p.toRingHom) h _

/-! ### An affine patch -/

variable {A}
variable (i : A.Point B)

abbrev OpenPatch : Prop :=
  IsOpenImmersion (Additive.toMul i).left

def domain : Set (A.Point ℂ) :=
  range fun f : B →ₐ[k] ℂ => A.map f i

open scoped Classical in
def coord (x : A.Point ℂ) (b : B) : ℂ :=
  if hx : x ∈ domain i then hx.choose b else 0


lemma map_mem (f : B →ₐ[k] ℂ) : A.map f i ∈ domain i := ⟨_, rfl⟩

variable [OpenPatch i]

lemma coord_map (f : B →ₐ[k] ℂ) (b : B) :
    coord i (A.map f i) b = f b := by
  let hx := map_mem i f
  rw [coord, dif_pos hx]
  have h : hx.choose = f :=
    specMap_patch_injective (Additive.toMul i) hx.choose_spec
  rw [h]

/-- If a plot passes through the patch, some principal neighborhood in
the plot lifts to the patch. -/
lemma lift_loc (x : A.Point R) (p : R →ₐ[k] ℂ) (hp : A.map p x ∈ domain i) :
    ∃ r : R, p r ≠ 0 ∧ ∃ f : B →ₐ[k] Localization.Away r,
      A.map f i = A.map (loc r) x := by
  let g := Additive.toMul i
  let h := Additive.toMul x
  have hop : IsOpen (h.left ⁻¹' range g.left) :=
    g.left.isOpenEmbedding.isOpen_range.preimage h.left.continuous
  have hmem : spot (specMap p) ∈ h.left ⁻¹' range g.left := by
    obtain ⟨f, hf⟩ := hp
    change specMap f ≫ g = specMap p ≫ h at hf
    exact ⟨spot (specMap f), congrArg spot hf⟩
  obtain ⟨r, hr, hsub⟩ := refine_open p _ hop hmem
  refine ⟨r, hr, lift_spec_patch g (specMap (loc r) ≫ h) ?_⟩
  rintro _ ⟨b, rfl⟩
  exact hsub (loc_mem _ b)

/-- Pulling back chart coordinates along a plot gives locally rational
functions on points, by `lift_loc`. -/
lemma reg_coord (u : ℂ →ₐ[k] R) (x : A.Point R) (p : R →ₐ[k] ℂ)
    (hp : A.map p x ∈ domain i) (b : B) :
    Reg u p (fun q => A.map q x ∈ domain i) (fun q => coord i (A.map q x) b) := by
  obtain ⟨r, hr, f, hf⟩ := lift_loc i x p hp
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r (f b)
  let ι := loc (k := k) r
  change f b * ι r ^ n = ι a at ha
  refine ⟨a * r, r ^ n * r, by rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ hr) hr,
    fun q _ hq => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hq
  obtain ⟨q', rfl⟩ := exists_loc r q hq.2
  dsimp only
  rw [A.map_comp, ← hf, ← A.map_comp]
  refine ⟨map_mem .., ?_⟩
  rw [coord_map, map_mul, map_mul, eq_div_iff (mul_ne_zero hq.1 hq.2), map_pow]
  change q' (f b) * (q' (ι r) ^ n * q' (ι r)) = q' (ι a) * q' (ι r)
  rw [← mul_assoc, ← map_pow, ← map_mul, ha]

variable {ι : Type} (g : ι → B)

def coords (x : A.Point ℂ) : ι → ℂ := fun j => coord i x (g j)

lemma open_coords (w : MvPolynomial ι ℂ) :
    IsOpen {x | x ∈ domain i ∧ eval (coords i g x) w ≠ 0} := by
  rintro R _ _ x u p hp ⟨hx, hw⟩
  exact ((reg_coord i u x p hx 0).eval
    (z := fun q => coords i g (A.map q x))
    (fun j => reg_coord i u x p hx (g j)) w).principal hp hw

lemma open_domain : IsOpen (domain i) := by
  simpa using open_coords i (fun _ : Unit => 0) 1

lemma coords_map (f : B →ₐ[k] ℂ) :
    coords i g (A.map f i) = f ∘ g :=
  funext fun _ => coord_map ..

lemma coords_inj (hg : Algebra.adjoin k (range g) = ⊤) :
    InjOn (coords i g) (domain i) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ he
  change coords i g (A.map s i) = coords i g (A.map t i) at he
  rw [coords_map, coords_map] at he
  have : s = t := AlgHom.ext_of_adjoin_eq_top hg (by
    rintro _ ⟨j, rfl⟩
    exact congrFun he j)
  rw [this]

omit [OpenPatch i] in
lemma auto_mem (σ : ℂ ≃ₐ[k] ℂ) (x : A.Point ℂ) :
    A.map σ.toAlgHom x ∈ domain i ↔ x ∈ domain i := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨σ.symm.toAlgHom.comp s, ?_⟩
    change A.map _ i = x
    change A.map _ i = _ at hs
    rw [A.map_comp, hs, ← A.map_comp]
    have : σ.symm.toAlgHom.comp σ.toAlgHom = AlgHom.id k ℂ :=
      AlgHom.ext fun a => σ.symm_apply_apply a
    rw [this, A.map_id]
  · rintro ⟨s, rfl⟩
    exact ⟨_, A.map_comp σ.toAlgHom s _⟩

lemma auto_coords (σ : ℂ ≃ₐ[k] ℂ) (x : A.Point ℂ) (hx : x ∈ domain i) :
    coords i g (A.map σ.toAlgHom x) = σ ∘ coords i g x := by
  obtain ⟨s, rfl⟩ := hx
  dsimp only
  rw [← A.map_comp, coords_map, coords_map]
  rfl

/-- Given a family of pairs of chart points, build a single plot of pairs
containing them. Moreover all its functions are polynomial in the two sets
of coordinates. We can simply take the subalgebra of functions on the
family generated by the coordinates. -/
lemma poly_plot (hg : Algebra.adjoin k (range g) = ⊤)
    {T : Type} (x y : T → B →ₐ[k] ℂ) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (u : ℂ →ₐ[k] R) (x₀ y₀ : B →ₐ[k] R) (p : T → R →ₐ[k] ℂ),
      (∀ t, Based u (p t)) ∧ (∀ t, (p t).comp x₀ = x t) ∧
      (∀ t, (p t).comp y₀ = y t) ∧
      (∀ r, ∃ w : MvPolynomial (ι ⊕ ι) ℂ,
        ∀ t, eval (Sum.elim (x t ∘ g) (y t ∘ g)) w = p t r) := by
  let xx : B →ₐ[k] T → ℂ := AlgHom.pi x
  let yy : B →ₐ[k] T → ℂ := AlgHom.pi y
  let c := Sum.elim (xx ∘ g) (yy ∘ g)
  let E := MvPolynomial.aeval (R := ℂ) c
  let R := E.range.restrictScalars k
  have hsub (f : B →ₐ[k] T → ℂ) (j : ι → ι ⊕ ι) (hj : ∀ l, c (j l) = f (g l))
      (b : B) : f b ∈ R := by
    change b ∈ R.comap f
    have hb : b ∈ Algebra.adjoin k (range g) := hg.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_le (S := R.comap f) ?_ hb
    rintro _ ⟨l, rfl⟩
    refine ⟨MvPolynomial.X (j l), (MvPolynomial.aeval_X _ _).trans (hj l)⟩
  let u := (IsScalarTower.toAlgHom k ℂ (T → ℂ)).codRestrict R
    (fun z => E.range.algebraMap_mem z)
  let p (t : T) := (Pi.evalAlgHom k _ t).comp R.val
  refine ⟨R, inferInstance, inferInstance, u,
    xx.codRestrict R (hsub xx Sum.inl fun _ => rfl),
    yy.codRestrict R (hsub yy Sum.inr fun _ => rfl),
    p, fun _ => AlgHom.ext fun _ => rfl, fun _ => AlgHom.ext fun _ => rfl,
    fun _ => AlgHom.ext fun _ => rfl, fun r => ?_⟩
  obtain ⟨w, hw⟩ := r.property
  refine ⟨w, fun t => ?_⟩
  let e := Pi.evalAlgHom ℂ (fun _ : T => ℂ) t
  have he : e.comp E = MvPolynomial.aeval (Sum.elim (x t ∘ g) (y t ∘ g)) :=
    (MvPolynomial.comp_aeval c e).trans (congrArg MvPolynomial.aeval
      (funext fun j => by cases j <;> rfl))
  rw [← MvPolynomial.aeval_eq_eval, ← he]
  exact congrArg (fun z => e z) hw

/-- Apply `reg_coord` to translated subtraction on the plot of pairs. -/
lemma sub_local (hg : Algebra.adjoin k (range g) = ⊤)
    (x y a : A.Point ℂ) (hx : x ∈ domain i) (hy : y ∈ domain i)
    (hz : x - y + a ∈ domain i) (j : ι) :
    ∃ n d : MvPolynomial (ι ⊕ ι) ℂ,
      eval (Sum.elim (coords i g x) (coords i g y)) d ≠ 0 ∧
      ∀ x' ∈ domain i, ∀ y' ∈ domain i, x' - y' + a ∈ domain i →
        eval (Sum.elim (coords i g x') (coords i g y')) d ≠ 0 →
          eval (Sum.elim (coords i g x') (coords i g y')) d * coords i g (x' - y' + a) j =
            eval (Sum.elim (coords i g x') (coords i g y')) n := by
  let T := (B →ₐ[k] ℂ) × (B →ₐ[k] ℂ)
  obtain ⟨R, _, _, u, x₀, y₀, p, hp, hx₀, hy₀, hpoly⟩ :=
    poly_plot g hg (T := T) Prod.fst Prod.snd
  let z := A.map x₀ i - A.map y₀ i + A.map u a
  have hz' (t : T) : A.map (p t) z = A.map t.1 i - A.map t.2 i + a := by
    rw [map_add, map_sub, map_const A _ (hp t), ← A.map_comp, hx₀, ← A.map_comp, hy₀]
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  obtain ⟨n, d, hd, h⟩ := reg_coord i u z (p (r, s)) (by rw [hz']; exact hz) (g j)
  obtain ⟨N, hN⟩ := hpoly n
  obtain ⟨D, hD⟩ := hpoly d
  refine ⟨N, D, ?_, ?_⟩
  · dsimp only
    rw [coords_map, coords_map]
    exact (hD (r, s)).trans_ne hd
  · rintro _ ⟨r', rfl⟩ _ ⟨s', rfl⟩ -
    dsimp only
    specialize hD (r', s')
    specialize hN (r', s')
    dsimp only at hD hN
    rw [coords_map, coords_map, hD, hN]
    intro hn
    have he := (h _ (hp (r', s')) hn).2
    dsimp only at he
    rw [hz'] at he
    rw [mul_comm]
    exact (eq_div_iff hn).mp he

/-- The condition on the relation says its complement is locally given,
on each translate, by nonvanishing of some polynomial. Thus the complement
satisfies the plot test by `reg_coord`, and we can apply `image_pair`. -/
lemma projection (h0 : 0 ∈ domain i)
    (J : Type) [Finite J] (S : A.Point ℂ → (J → ℂ) → Prop)
    (hs : ∀ (a : A.Point ℂ) (x) (_ : x ∈ domain i) (y), ¬ S (x + a) y →
      ∃ p : MvPolynomial (ι ⊕ J) ℂ, eval (Sum.elim (coords i g x) y) p ≠ 0 ∧
        ∀ u ∈ domain i, ∀ v, S (u + a) v → eval (Sum.elim (coords i g u) v) p = 0)
    (y : J → ℂ) (hy : ∀ x, ¬ S x y) :
    ∃ p : MvPolynomial J ℂ, eval y p ≠ 0 ∧ ∀ x v, S x v → eval v p = 0 := by
  let C := IsScalarTower.toAlgHom k ℂ (MvPolynomial J ℂ)
  let z (p : MvPolynomial J ℂ →ₐ[k] ℂ) (j : J) := p (MvPolynomial.X j)
  let T x p := ¬ S x (z p)
  have hT : OpenTest A C T := by
    intro R _ _ x u p hp hnot
    let a := A.map p x
    let d := u.comp C
    let x₀ := x - A.map d a
    have e₀ : A.map p x₀ = 0 := by
      rw [map_sub, map_const A _ hp, sub_self]
    obtain ⟨w, hw, h⟩ := hs a 0 h0 (z (p.comp u)) (by rwa [zero_add])
    let z' (q : R →ₐ[k] ℂ) := Sum.elim (coords i g (A.map q x₀)) (z (q.comp u))
    have hw' : eval (z' p) w ≠ 0 := by dsimp only [z']; rwa [e₀]
    have hr := reg_coord i d x₀ p (by rwa [e₀])
    obtain ⟨r, hr, hr'⟩ := ((hr 0).eval (z := z') (by
      rintro (l | j)
      · exact hr (g l)
      · exact (hr 0).query (u (MvPolynomial.X j))) w).principal hp hw'
    refine ⟨r, hr, fun q hqr hq hS => ?_⟩
    obtain ⟨hm, hn⟩ := hr' q hqr hq
    exact hn (h _ hm _ (by rw [map_sub, map_const A _ hq, sub_add_cancel]; exact hS))
  have hc : LocallyOfFiniteType (specMap C).left := by
    have := RingHom.finiteType_algebraMap (A := ℂ) (B := MvPolynomial J ℂ)
    exact HasRingHomProperty.Spec_iff.mpr (this.mpr inferInstance)
  let pt (v : J → ℂ) := (MvPolynomial.aeval (R := ℂ) v).restrictScalars k
  have hb v : Based C (pt v) := AlgHom.ext fun x =>
    (MvPolynomial.aeval (R := ℂ) v).commutes x
  have he v : z (pt v) = v := funext fun j => MvPolynomial.aeval_X v j
  obtain ⟨b, hb₀, hb₁⟩ := image_pair A C hc T hT (pt y) (hb y) (by
    dsimp only [T]
    rwa [he])
  refine ⟨b, ?_, fun x v h => ?_⟩
  · rw [← MvPolynomial.aeval_eq_eval]
    exact hb₀
  · rw [← MvPolynomial.aeval_eq_eval]
    by_contra h'
    exact hb₁ (pt v) h' (hb v) x (by rwa [he])

lemma extract (A : AbVar k) :
    ∃ (_ : TopologicalSpace (A.Point ℂ)) (C : Chart (A.Point ℂ)),
      ∀ σ : ℂ ≃ₐ[k] ℂ, C.Compatible σ.toRingEquiv (A.map σ.toAlgHom) := by
  let zero := Additive.toMul (0 : A.Point ℂ)
  obtain ⟨B, _, _, j, hj, h⟩ := exists_spec_patch (spot zero)
  have := finiteType_patch j
  obtain ⟨w, hw⟩ := Algebra.FiniteType.out (R := k) (A := B)
  let i := Additive.ofMul j
  have : OpenPatch (A := A) i := hj
  have h0 : (0 : A.Point ℂ) ∈ domain i := lift_spot j zero h
  let g : w → B := Subtype.val
  have hg : Algebra.adjoin k (range g) = ⊤ := by
    have : range g = w := by ext; simp [g]
    rwa [this]
  let C : Chart (A.Point ℂ) := {
    irred := irred A
    continuous_sub_left := continuous_sub_left A
    U := domain i
    isOpen := open_domain i
    nonempty := ⟨0, h0⟩
    ι := w
    c := coords i g
    inj := coords_inj i g hg
    open_poly := open_coords i g
    sub_local := sub_local i g hg
    projection := projection i g h0 }
  exact ⟨_, C, fun σ => ⟨auto_mem i σ, auto_coords i g σ⟩⟩

end SAV.Projectivize.Test

namespace SAV.Projectivize

public instance chartBridge : ChartBridge where
  exists_chart := Test.extract

end SAV.Projectivize
