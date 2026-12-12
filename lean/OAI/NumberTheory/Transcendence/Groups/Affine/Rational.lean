module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
public import OAI.NumberTheory.Transcendence.Groups.RationalPoint
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Flat.Basic

/-!
# Descent of coordinates

Equivariant functions on a set defined over K satisfy linear independence
descent: they are linearly independent over K iff they are over ℂ.
Consequently, on a subset of a rationally framed space defined over K:

* `rcoords` is generated as a K-algebra by the restrictions of any family of
  equivariant coordinates generating `coords`;
* after extension of scalars one recovers the complex coordinate ring
  (`DefinedOver.baseChange`).

In particular the regularity and equivariance tests together give exactly
the functions given by polynomials over K. And we have characterizations
of `zClosureOver` by equations over K.

These results do not need finite type, and work for arbitrary embedded K.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set
open scoped TensorProduct

variable {X : Type} [HasSigma X] {K : Type} [Field K] [Algebra K ℂ]
variable {s : Set X} {ι : Type}

/-! ## Linear independence descent -/

/-- Descent of span membership. -/
theorem DefinedOver.mem_span_iff (hs : DefinedOver K s)
    {f : s → ℂ} (hf : RationalOn K f)
    {u : Set (s → ℂ)} (hu : ∀ g ∈ u, RationalOn K g) :
    f ∈ Submodule.span ℂ u ↔ f ∈ Submodule.span K u := by
  refine ⟨fun h => ?_, fun h => Submodule.span_subset_span K ℂ u h⟩
  obtain ⟨b, hb, e, li⟩ := exists_linearIndependent ℂ u
  rw [← e, ← Subtype.range_val (s := b)] at h
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  rw [Finsupp.sum] at hc
  rw [← hc]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hci : IsRationalPoint K (c i) := by
    intro σ hσ
    apply sub_eq_zero.mp
    refine linearIndependent_iff'.mp li _ (fun j => σ (c j) - c j) ?_ i hi
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [hc, sub_eq_zero]
    funext x
    let y : s := ⟨_, hs σ.symm hσ.symm x.prop⟩
    have hy : twist σ y.val = x.val := twist_twist_symm ..
    rw [← hf.twist_eq hσ hy, ← hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, twist_complex, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← (hu _ (hb j.prop)).twist_eq hσ hy]
    rfl
  obtain ⟨a, ha⟩ := isRationalPoint_iff.mp hci
  rw [← ha, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hb i.prop))

theorem DefinedOver.linearIndependent_iff (hs : DefinedOver K s)
    {f : ι → s → ℂ} (hf : ∀ i, RationalOn K (f i)) :
    LinearIndependent ℂ f ↔ LinearIndependent K f := by
  simp only [linearIndependent_iff_notMem_span]
  refine forall_congr' fun i => not_congr (hs.mem_span_iff (hf i) ?_)
  rintro _ ⟨j,-,rfl⟩
  exact hf j

theorem DefinedOver.mem_adjoin_iff (hs : DefinedOver K s)
    {f : s → ℂ} (hf : RationalOn K f)
    {u : Set (s → ℂ)} (hu : ∀ g ∈ u, RationalOn K g) :
    f ∈ Algebra.adjoin ℂ u ↔ f ∈ Algebra.adjoin K u := by
  rw [← Subalgebra.mem_toSubmodule, ← Subalgebra.mem_toSubmodule (Algebra.adjoin K u),
    Algebra.adjoin_eq_span, Algebra.adjoin_eq_span]
  apply hs.mem_span_iff hf
  intro g hg
  exact Submonoid.closure_induction hu (rationalOn_const isRationalPoint_one)
    (fun _ _ _ _ ha hb => ha.mul hb) hg

/-- The conjugates of K-linearly independent numbers satisfy no nonzero
simultaneous homogeneous linear equation. -/
theorem eq_zero_of_conjugates {c : ι → ℂ} (li : LinearIndependent K c)
    {I : Finset ι} {a : ι → ℂ}
    (h : ∀ σ : GalC, Fixes σ K → ∑ i ∈ I, σ (c i) * a i = 0) :
    ∀ i ∈ I, a i = 0 := by
  let s := {x | ∃ σ : GalC, Fixes σ K ∧ twist σ c = x}
  have hs : DefinedOver K s := by
    rintro τ hτ _ ⟨σ,hσ,rfl⟩
    exact ⟨σ.trans τ, hσ.trans hτ, twist_trans ..⟩
  let x : s := ⟨c, .refl _, .refl _, twist_refl c⟩
  let f (i : ι) (y : s) := y.val i
  have lf : LinearIndependent ℂ f :=
    (hs.linearIndependent_iff (fun _ _ _ _ _ _ => rfl)).mpr
      (LinearIndependent.of_comp (LinearMap.proj x) li)
  refine linearIndependent_iff'.mp lf I a ?_
  funext y
  obtain ⟨_, σ, hσ, rfl⟩ := y
  simpa [Finset.sum_apply, f, mul_comm] using h σ hσ

/-- If a linear combination vanishes on a defined set and the scalar
coefficients are independent over K, each summand vanishes. -/
theorem DefinedOver.eq_zero_of_sum (hs : DefinedOver K s)
    {I : Finset ι} {c : ι → ℂ} (li : LinearIndependent K c)
    {f : ι → s → ℂ} (hf : ∀ i, RationalOn K (f i))
    (h : ∀ x, ∑ i ∈ I, c i * f i x = 0) :
    ∀ i ∈ I, f i = 0 := by
  intro i hi
  funext x
  refine eq_zero_of_conjugates li (a := fun j => f j x) ?_ i hi
  intro σ hσ
  let y : s := ⟨_, hs σ.symm hσ.symm x.prop⟩
  have hy : twist σ y.val = x.val := twist_twist_symm ..
  simp_rw [← fun j => (hf j).twist_eq hσ hy, twist_complex,
    ← map_mul, ← map_sum, h, map_zero]

theorem twist_mv_aeval {σ : GalC} (h : Fixes σ K) (x : ι → ℂ) (p : MvPolynomial ι K) :
    twist σ (MvPolynomial.aeval x p) = MvPolynomial.aeval (twist σ x) p :=
  MvPolynomial.comp_aeval_apply x h.algEquiv.toAlgHom p

theorem EquivariantOver.mv_aeval {g : X → ι → ℂ}
    (hg : EquivariantOver K g) (p : MvPolynomial ι K) :
    EquivariantOver K (fun x => MvPolynomial.aeval (g x) p) := by
  intro σ h x
  rw [twist_mv_aeval h, hg σ h]

theorem RationalOn.mv_aeval {g : s → ι → ℂ}
    (hg : RationalOn K g) (p : MvPolynomial ι K) :
    RationalOn K (fun x => MvPolynomial.aeval (g x) p) :=
  (equivariantOver_id.mv_aeval p).comp_rationalOn hg

/-! ## Coordinate ring over K -/

variable [Preaffine X]

theorem mem_rcoords_iff {f : s → ℂ} :
    f ∈ rcoords K s ↔ Regular f ∧ RationalOn K f := by rw [regular_iff]; rfl

theorem Regular.mem_rcoords {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    f ∈ rcoords K s := mem_rcoords_iff.mpr ⟨hf, hr⟩

theorem regular_rcoord (f : rcoords K s) : Regular f.val :=
  (mem_rcoords_iff.mp f.prop).1

theorem rationalOn_rcoord (f : rcoords K s) : RationalOn K f.val := f.prop.2

def Regular.rcoord {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) : rcoords K s :=
  ⟨f, hf.mem_rcoords hr⟩

@[simp] theorem Regular.rcoord_val {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    (hf.rcoord hr).val = f := rfl

theorem rcoords_complex : rcoords ℂ s = coords s := by
  ext
  simp [mem_rcoords_iff, regular_iff]

/-- Inclusion from the rational coordinate ring. -/
def rcoordsMap (K : Type) [Field K] [Algebra K ℂ] (s : Set X) :
    rcoords K s →ₐ[K] coords s :=
  (rcoords K s).val.codRestrict ((coords s).restrictScalars K) (fun f => f.prop.1)

@[simp] theorem rcoordsMap_val (f : rcoords K s) :
    (rcoordsMap K s f).val = f.val := rfl

theorem rcoordsMap_injective : Function.Injective (rcoordsMap K s) :=
  fun _ _ h => Subtype.ext (congrArg (fun f : coords s => f.val) h)

/-- The algebra point in the rational model. -/
def rpoint (K : Type) [Field K] [Algebra K ℂ] (x : s) :
    rcoords K s →ₐ[K] ℂ :=
  ((point x).restrictScalars K).comp (rcoordsMap K s)

@[simp] theorem rpoint_apply (x : s) (f : rcoords K s) : rpoint K x f = f.val x := rfl

theorem rcoord_mv_aeval_apply (f : ι → rcoords K s) (p : MvPolynomial ι K) (x : s) :
    (MvPolynomial.aeval f p).val x = MvPolynomial.aeval (fun i => (f i).val x) p :=
  MvPolynomial.comp_aeval_apply f (rpoint K x) p

/-! ## Descent of generators -/

theorem DefinedOver.adjoin_rcoords (hs : DefinedOver K s)
    {u : Set (s → ℂ)} (hu : ∀ f ∈ u, RationalOn K f) (h : Algebra.adjoin ℂ u = coords s) :
    Algebra.adjoin K u = rcoords K s := by
  apply le_antisymm
  · refine Algebra.adjoin_le (fun f hf => ⟨?_, hu _ hf⟩)
    rw [← h]
    exact Algebra.subset_adjoin hf
  · intro f hf
    apply (hs.mem_adjoin_iff hf.2 hu).mp
    rw [h]
    exact hf.1

theorem ZInducing.adjoin_rcoords {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s) :
    Algebra.adjoin K (range fun i x => g x i) = rcoords K s :=
  hs.adjoin_rcoords (forall_mem_range.mpr (rationalOn_pi_iff.mp hr))
    (zInducing_pi_complex_iff.mp hg)

theorem ZInducing.adjoin_eq_top_rcoords {f : ι → rcoords K s}
    (hf : ZInducing fun x i => (f i).val x) (hs : DefinedOver K s) :
    Algebra.adjoin K (range f) = ⊤ := by
  apply Subalgebra.map_injective (f := (rcoords K s).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← range_comp, Algebra.map_top, Subalgebra.range_val]
  exact hf.adjoin_rcoords (rationalOn_pi_iff.mpr fun _ => rationalOn_rcoord _) hs

theorem ZInducing.surjective_aeval_rcoords {f : ι → rcoords K s}
    (hf : ZInducing fun x i => (f i).val x) (hs : DefinedOver K s) :
    Function.Surjective (MvPolynomial.aeval (R := K) f) := by
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]
  exact hf.adjoin_eq_top_rcoords hs

theorem ZInducing.mem_rcoords_iff {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {f : s → ℂ} :
    f ∈ rcoords K s ↔ ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x := by
  constructor
  · intro hf
    let v i := (hg.regular.apply i).rcoord (rationalOn_pi_iff.mp hr i)
    obtain ⟨p,hp⟩ := hg.surjective_aeval_rcoords (f := v) hs ⟨f,hf⟩
    exact ⟨p, fun x => (rcoord_mv_aeval_apply v p x).symm.trans
      (congrFun (congrArg Subtype.val hp) x)⟩
  · rintro ⟨p,hp⟩
    rw [← funext hp]
    exact (hg.regular.mv_aeval p).mem_rcoords (hr.mv_aeval p)

theorem ZInducing.regular_rationalOn_iff {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {f : s → ℂ} :
    Regular f ∧ RationalOn K f ↔
      ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x :=
  Groups.mem_rcoords_iff.symm.trans (hg.mem_rcoords_iff hr hs)

theorem ZInducing.regular_equivariantOver_iff {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) {f : X → ℂ} :
    Regular f ∧ EquivariantOver K f ↔
      ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x := by
  constructor
  · rintro ⟨hf,he⟩
    obtain ⟨p,hp⟩ := ((hg.restrict univ).regular_rationalOn_iff
      (hr.restrict _) definedOver_univ).mp ⟨hf.restrict univ, he.restrict _⟩
    exact ⟨p, fun x => hp ⟨x,trivial⟩⟩
  · rintro ⟨p,hp⟩
    rw [← funext hp]
    exact ⟨hg.regular.mv_aeval p, hr.mv_aeval p⟩

variable [RationalFrame X]

theorem Regular.exists_extend_equivariantOver (hs : DefinedOver K s)
    {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    ∃ g : X → ℂ, Regular g ∧ EquivariantOver K g ∧ ∀ x : s, g x = f x := by
  obtain ⟨ι,p,hp,hpr⟩ := exists_zInducing_rat X
  obtain ⟨q,hq⟩ := ((hp.restrict s).regular_rationalOn_iff
    ((hpr.of_rat K).restrict s) hs).mp ⟨hf,hr⟩
  exact ⟨_, hp.regular.mv_aeval q, (hpr.of_rat K).mv_aeval q, hq⟩

theorem DefinedOver.fg_rcoords [ZFiniteType X] (hs : DefinedOver K s) :
    (rcoords K s).FG := by
  obtain ⟨n,p,hp,hpr⟩ := exists_zInducing_fin_rat (ZFiniteType.fg X)
  exact Subalgebra.fg_def.mpr
    ⟨_, finite_range _, (hp.restrict s).adjoin_rcoords ((hpr.of_rat K).restrict s) hs⟩

theorem DefinedOver.finiteType_rcoords [ZFiniteType X] (hs : DefinedOver K s) :
    Algebra.FiniteType K (rcoords K s) :=
  (Subalgebra.fg_iff_finiteType _).mp hs.fg_rcoords

/-! ## Base change from rational coordinates -/

theorem adjoin_rcoords_eq_coords :
    Algebra.adjoin ℂ (rcoords K s : Set (s → ℂ)) = coords s := by
  refine le_antisymm (Algebra.adjoin_le fun _ hf => hf.1) ?_
  obtain ⟨ι,p,hp,hpr⟩ := exists_zInducing_rat X
  rw [← zInducing_pi_complex_iff.mp (hp.restrict s)]
  exact Algebra.adjoin_mono (range_subset_iff.mpr fun i =>
    ((hp.regular.apply i).restrict s).mem_rcoords
      ((equivariantOver_pi_iff.mp hpr i).of_rat K |>.restrict s))

theorem zInducing_rcoords :
    ZInducing (fun x (f : rcoords K s) => f.val x) :=
  zInducing_of_adjoin (adjoin_rcoords_eq_coords (K := K))

theorem adjoin_range_rcoordsMap :
    Algebra.adjoin ℂ (range (rcoordsMap K s)) = ⊤ :=
  zInducing_coord_iff.mp zInducing_rcoords

theorem span_range_rcoordsMap :
    Submodule.span ℂ (range (rcoordsMap K s)) = ⊤ := by
  rw [← show (⊤ : Subalgebra ℂ (coords s)).toSubmodule = ⊤ from rfl,
    ← adjoin_range_rcoordsMap (K := K), Algebra.adjoin_eq_span]
  exact congrArg (fun u : Submonoid (coords s) => Submodule.span ℂ (u : Set (coords s)))
    (Submonoid.closure_eq (rcoordsMap K s).range.toSubmonoid).symm

theorem span_rcoords :
    Submodule.span ℂ (rcoords K s : Set (s → ℂ)) = (coords s).toSubmodule := by
  rw [← adjoin_rcoords_eq_coords (K := K), Algebra.adjoin_eq_span]
  exact congrArg (fun u : Submonoid (s → ℂ) => Submodule.span ℂ (u : Set (s → ℂ)))
    (Submonoid.closure_eq (rcoords K s).toSubmonoid).symm

theorem surjective_baseChange_rcoordsMap :
    Function.Surjective (AlgHom.liftEquiv K ℂ _ _ (rcoordsMap K s)) := by
  rw [← AlgHom.range_eq_top]
  apply top_unique
  conv_lhs => rw [← adjoin_range_rcoordsMap (K := K)]
  exact Algebra.adjoin_le (range_subset_iff.mpr fun f =>
    ⟨1 ⊗ₜ f, (AlgHom.liftEquiv_tmul ..).trans (one_smul ..)⟩)

omit [RationalFrame X] in
theorem DefinedOver.injective_baseChange_rcoordsMap (hs : DefinedOver K s) :
    Function.Injective (AlgHom.liftEquiv K ℂ _ _ (rcoordsMap K s)) := by
  apply (injective_iff_map_eq_zero _).mpr
  let b := Module.Free.chooseBasis K ℂ
  intro z hz
  obtain ⟨f,rfl⟩ := TensorProduct.eq_repr_basis_left b z
  rw [Finsupp.sum, map_sum] at hz
  simp_rw [AlgHom.liftEquiv_tmul] at hz
  have he (x : s) : ∑ i ∈ f.support, b i * (f i).val x = 0 := by
    simpa [smul_eq_mul] using congrArg (point x) hz
  apply Finset.sum_eq_zero
  intro i hi
  have hv := hs.eq_zero_of_sum b.linearIndependent (fun j => rationalOn_rcoord (f j)) he i hi
  rw [show f i = 0 from Subtype.ext hv]
  exact TensorProduct.tmul_zero _ _

/-- On a set defined over K, the coordinate algebra is the base change. -/
def DefinedOver.baseChange (hs : DefinedOver K s) :
    ℂ ⊗[K] rcoords K s ≃ₐ[ℂ] coords s :=
  AlgEquiv.ofBijective _
    ⟨hs.injective_baseChange_rcoordsMap, surjective_baseChange_rcoordsMap⟩

@[simp] theorem DefinedOver.baseChange_tmul (hs : DefinedOver K s)
    (z : ℂ) (f : rcoords K s) :
    hs.baseChange (z ⊗ₜ f) = z • rcoordsMap K s f :=
  AlgHom.liftEquiv_tmul (rcoordsMap K s) z f

@[simp] theorem DefinedOver.baseChange_symm_rcoordsMap (hs : DefinedOver K s)
    (f : rcoords K s) :
    hs.baseChange.symm (rcoordsMap K s f) = 1 ⊗ₜ f :=
  hs.baseChange.injective (by simp)

/-- Expand an arbitrary coordinate with coefficients in a basis over K.
(The summand functions are themselves equivariant coordinates.) -/
theorem exists_rcoords_sum (b : Module.Basis ι K ℂ) (f : coords s) :
    ∃ (I : Finset ι) (g : ι → rcoords K s),
      ∑ i ∈ I, b i • rcoordsMap K s (g i) = f := by
  obtain ⟨z,rfl⟩ := surjective_baseChange_rcoordsMap (K := K) f
  obtain ⟨g,rfl⟩ := TensorProduct.eq_repr_basis_left b z
  exact ⟨g.support, g, by simp [Finsupp.sum, AlgHom.liftEquiv_tmul]⟩

theorem Regular.exists_rationalOn_sum (b : Module.Basis ι K ℂ)
    {f : s → ℂ} (hf : Regular f) :
    ∃ (I : Finset ι) (g : ι → s → ℂ), (∀ i, Regular (g i)) ∧ (∀ i, RationalOn K (g i)) ∧
      ∀ x, ∑ i ∈ I, b i * g i x = f x := by
  obtain ⟨I,g,hg⟩ := exists_rcoords_sum b hf.coord
  refine ⟨I, fun i => (g i).val, fun _ => regular_rcoord _, fun _ => rationalOn_rcoord _,
    fun x => ?_⟩
  simpa [smul_eq_mul] using congrArg (point x) hg

theorem Regular.exists_equivariantOver_sum (b : Module.Basis ι K ℂ)
    {f : X → ℂ} (hf : Regular f) :
    ∃ (I : Finset ι) (g : ι → X → ℂ), (∀ i, Regular (g i)) ∧
      (∀ i, EquivariantOver K (g i)) ∧ ∀ x, ∑ i ∈ I, b i * g i x = f x := by
  obtain ⟨I,g,hg,hr,h⟩ := (hf.restrict univ).exists_rationalOn_sum b
  have he : Regular (fun x => (⟨x,trivial⟩ : (univ : Set X))) := by fun_prop
  exact ⟨I, _, fun i => (hg i).comp he, fun i σ hσ x => hr i σ hσ x _ _, fun x => h _⟩

/-! ## Closure over K by equations -/

variable {x : X}

omit [RationalFrame X] in
theorem Regular.eq_zero_of_mem_zClosureOver {f : X → ℂ} (hf : Regular f)
    (he : EquivariantOver K f) (h : ∀ y ∈ s, f y = 0) (hx : x ∈ zClosureOver K s) :
    f x = 0 :=
  zClosureOver_minimal h hf.zClosed_eq_zero
    ((definedOver_singleton_iff.mpr isRationalPoint_zero).preimage he) hx

theorem ZClosed.exists_equivariantOver (hs : ZClosed s) (hd : DefinedOver K s) (hx : x ∉ s) :
    ∃ f : X → ℂ, Regular f ∧ EquivariantOver K f ∧ (∀ y ∈ s, f y = 0) ∧ f x ≠ 0 := by
  obtain ⟨f,hf,hfx⟩ := hs.exists_coord hx
  let b := Module.Free.chooseBasis K ℂ
  obtain ⟨I,g,hg,hr,h⟩ := (regular_coord f).exists_equivariantOver_sum b
  have hz := hd.eq_zero_of_sum (I := I) b.linearIndependent (fun i => (hr i).restrict s)
    (fun y => (h _).trans (hf _ y.prop))
  obtain ⟨i,hi,hix⟩ : ∃ i ∈ I, g i x ≠ 0 := by
    by_contra! hc
    exact hfx ((h x).symm.trans (Finset.sum_eq_zero fun i hi => by rw [hc i hi, mul_zero]))
  exact ⟨_,hg i,hr i,fun y hy => congrFun (hz i hi) ⟨y,hy⟩,hix⟩

theorem mem_zClosureOver_iff :
    x ∈ zClosureOver K s ↔
      ∀ f : X → ℂ, Regular f → EquivariantOver K f → (∀ y ∈ s, f y = 0) → f x = 0 := by
  refine ⟨fun hx _ hf he h => hf.eq_zero_of_mem_zClosureOver he h hx, fun h => ?_⟩
  by_contra hc
  obtain ⟨f,hf,he,hz,hn⟩ :=
    zClosed_zClosureOver.exists_equivariantOver definedOver_zClosureOver hc
  exact hn (h f hf he fun _ hy => hz _ (subset_zClosureOver hy))

theorem ZInducing.mem_zClosureOver_iff_polynomial {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) :
    x ∈ zClosureOver K s ↔
      ∀ p : MvPolynomial ι K, (∀ y ∈ s, MvPolynomial.aeval (g y) p = 0) →
        MvPolynomial.aeval (g x) p = 0 := by
  rw [mem_zClosureOver_iff]
  refine ⟨fun h p => h _ (hg.regular.mv_aeval p) (hr.mv_aeval p), fun h f hf he => ?_⟩
  obtain ⟨p,hp⟩ := (hg.regular_equivariantOver_iff hr).mp ⟨hf,he⟩
  rw [← funext hp]
  exact h p

theorem DefinedOver.mem_zClosureOver_iff_rcoords
    (hs : DefinedOver K s) {t : Set s} {y : s} :
    y.val ∈ zClosureOver K (Subtype.val '' t) ↔
      ∀ f : rcoords K s, (∀ z ∈ t, f.val z = 0) → f.val y = 0 := by
  rw [mem_zClosureOver_iff]
  constructor
  · intro h f hf
    obtain ⟨g,hg,he,e⟩ := (regular_rcoord f).exists_extend_equivariantOver hs (rationalOn_rcoord f)
    rw [← e y]
    apply h g hg he
    rintro _ ⟨z,hz,rfl⟩
    rw [e z, hf z hz]
  · intro h f hf he hf0
    exact h ((hf.restrict s).rcoord (he.restrict s)) (fun _ hz => hf0 _ (mem_image_of_mem _ hz))

theorem ZInducing.mem_zClosureOver_iff_polynomial_on {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {t : Set s} {y : s} :
    y.val ∈ zClosureOver K (Subtype.val '' t) ↔
      ∀ p : MvPolynomial ι K, (∀ z ∈ t, MvPolynomial.aeval (g z) p = 0) →
        MvPolynomial.aeval (g y) p = 0 := by
  rw [hs.mem_zClosureOver_iff_rcoords]
  refine ⟨fun h p => h ((hg.regular.mv_aeval p).rcoord (hr.mv_aeval p)), fun h f => ?_⟩
  obtain ⟨p,hp⟩ := (hg.mem_rcoords_iff hr hs).mp f.prop
  rw [← funext hp]
  exact h p

/-! ## Points and ideals -/

section

variable {A : Type*} [Semiring A] [Algebra K A] [Algebra ℂ A] [IsScalarTower K ℂ A]

/-- Universal property of extending scalars on coordinates. -/
def DefinedOver.lift (hs : DefinedOver K s) (f : rcoords K s →ₐ[K] A) :
    coords s →ₐ[ℂ] A :=
  (AlgHom.liftEquiv K ℂ _ _ f).comp hs.baseChange.symm.toAlgHom

@[simp] theorem DefinedOver.lift_rcoordsMap (hs : DefinedOver K s)
    (f : rcoords K s →ₐ[K] A) (g : rcoords K s) :
    hs.lift f (rcoordsMap K s g) = f g := by
  simp [lift, AlgHom.liftEquiv_tmul]

end

theorem rcoordsMap_algHom_ext {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : coords s →ₐ[ℂ] A} (h : ∀ i, f (rcoordsMap K s i) = g (rcoordsMap K s i)) :
    f = g := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_range_rcoordsMap (K := K))
  rintro _ ⟨i,rfl⟩
  exact h i

theorem rpoint_injective [ZSeparated s] :
    Function.Injective (rpoint K : s → _) :=
  fun _ _ h => (zInducing_rcoords (K := K)).injective (funext (DFunLike.congr_fun h))

theorem DefinedOver.bijective_rpoint [Affine s] (hs : DefinedOver K s) :
    Function.Bijective (rpoint K : s → _) := by
  refine ⟨rpoint_injective, fun f => ?_⟩
  obtain ⟨x,hx⟩ := (Affine.bijective_point _).2 (hs.lift f)
  exact ⟨x, AlgHom.ext fun g =>
    (DFunLike.congr_fun hx (rcoordsMap K s g)).trans (hs.lift_rcoordsMap f g)⟩

/-- Any K-algebra embeds in a complex algebra. -/
theorem exists_extension_complex (R : Type) [CommRing R] [Algebra K R] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra ℂ A)
      (_ : IsScalarTower K ℂ A) (j : R →ₐ[K] A), Function.Injective j :=
  ⟨ℂ ⊗[K] R, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.TensorProduct.includeRight,
    Algebra.TensorProduct.includeRight_injective (algebraMap K ℂ).injective⟩

theorem DefinedOver.comap_map_rcoordsMap (hs : DefinedOver K s) (I : Ideal (rcoords K s)) :
    Ideal.comap (rcoordsMap K s) (I.map (rcoordsMap K s)) = I := by
  obtain ⟨A,_,_,_,_,j,hj⟩ := exists_extension_complex (K := K) (rcoords K s ⧸ I)
  let f := hs.lift (j.comp (Ideal.Quotient.mkₐ K I))
  have hf (g : rcoords K s) : rcoordsMap K s g ∈ RingHom.ker f ↔ g ∈ I := by
    rw [RingHom.mem_ker, hs.lift_rcoordsMap, AlgHom.comp_apply,
      map_eq_zero_iff j hj]
    exact Ideal.Quotient.eq_zero_iff_mem
  have le : I.map (rcoordsMap K s) ≤ RingHom.ker f :=
    Ideal.map_le_iff_le_comap.mpr fun g hg => (hf g).mpr hg
  exact le_antisymm (fun g hg => (hf g).mp (le hg)) Ideal.le_comap_map

theorem DefinedOver.rcoordsMap_mem_map_iff (hs : DefinedOver K s)
    {I : Ideal (rcoords K s)} {f : rcoords K s} :
    rcoordsMap K s f ∈ I.map (rcoordsMap K s) ↔ f ∈ I := by
  rw [← Ideal.mem_comap, hs.comap_map_rcoordsMap]

end OAI.NumberTheory.Transcendence.Groups
