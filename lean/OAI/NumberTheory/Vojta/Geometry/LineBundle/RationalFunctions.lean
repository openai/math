module

public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
public import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import Mathlib.Topology.Spectral.ConstructibleTopology
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension

/-!
# Bigness and rational functions

We include the bridge to full Iitaka dimension:
`big_iff`: some positive power has a nonzero section, and
the function field is algebraic over the ratio field of sections
(ratios taken among sections of the same power).

Key to the algebraic ⇒ big direction: each non-generic point has
a nonzero section of some power vanishing there. Else the ratio field
would be contained in the local ring and then the latter would be
a field. Now use constructible-compactness to cover the complement
of a nonempty affine by finitely many such vanishing loci.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle Filter

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} [IsIntegral X] {L : X.Line}

lemma eff_iff_atGen :
    Eff L ↔ ∃ s : X.Raw, L.Reg s ∧ X.atGen s ≠ 0 := by
  constructor
  · intro h
    obtain ⟨s, hs, hx⟩ := h.exists_section
    exact ⟨s, hs, (show IsUnit (X.atGen s) from hx).ne_zero⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, genericPoint X, (isUnit_iff_ne_zero (a := X.atGen s)).mpr hx⟩

section

variable [CompactSpace X] [QuasiSeparatedSpace X]

lemma Big.ratio (h : Big L) (f : X.Fn) :
    ∃ (n : ℕ) (s t : X.Raw), (L^n).Reg s ∧ (L^n).Reg t ∧
      X.atGen s ≠ 0 ∧ X.atGen t = f * X.atGen s := by
  obtain ⟨r, hr, he⟩ := X.exists_regAt (x := genericPoint X) f
  obtain ⟨U, hx, hr⟩ := hr.exists_regOn
  obtain ⟨d, _, s, hs, hx, _, hi⟩ := h.exists_unitOpen_le hx
  obtain ⟨n, t, ht, heq, _⟩ := (hs.eventually_extend_func (t := r) (fun x h => hr x (hi h))).exists
  refine ⟨d*n, s^n, t, ?_⟩
  rw [pow_mul, map_pow]
  have nz : IsUnit (X.atGen s) := hs.mem_unitOpen.mp hx
  refine ⟨hs.pow _, ht, pow_ne_zero _ nz.ne_zero, ?_⟩
  rw [mul_comm, ← show X.atGen r = f from he]
  exact heq _ hx

lemma Big.eventually_ratios (h : Big L) (M : X.Line) {S : Set X.Fn} (hS : S.Finite) :
    ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n * M).Reg s ∧ X.atGen s ≠ 0 ∧
      ∀ f ∈ S, ∃ t : X.Raw, (L^n * M).Reg t ∧ X.atGen t = f * X.atGen s := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    filter_upwards [h.eventually_eff_big M] with n hn
    obtain ⟨s, hs, hx⟩ := eff_iff_atGen.mp hn.1
    exact ⟨s, hs, hx, by simp⟩
  | @insert f S _ _ ih =>
    obtain ⟨d, s₀, t₀, hs₀, ht₀, hx₀, he₀⟩ := h.ratio f
    refine eventually_of_add d ?_
    filter_upwards [ih] with n hn
    obtain ⟨s, hs, hx, h⟩ := hn
    rw [pow_add, mul_assoc]
    refine ⟨_, hs₀.mul hs, by rw [map_mul]; exact mul_ne_zero hx₀ hx, ?_⟩
    rintro g (rfl|hg)
    · exact ⟨_, ht₀.mul hs, by rw [map_mul, he₀, mul_assoc, map_mul]⟩
    · obtain ⟨t, ht, he⟩ := h g hg
      exact ⟨_, hs₀.mul ht, by rw [map_mul, he, map_mul, mul_left_comm]⟩

end

/-- Field of ratios of sections of powers (including the 0th power). -/
def ratioField (L : X.Line) : Subfield X.Fn where
  carrier := {f | ∃ (n : ℕ) (s t : X.Raw), (L^n).Reg s ∧ (L^n).Reg t ∧
    X.atGen s ≠ 0 ∧ X.atGen t = f * X.atGen s}
  zero_mem' := ⟨0, 1, 0, by rw [pow_zero]; exact reg_one _, reg_zero _, by simp⟩
  one_mem' := ⟨0, 1, 1, by rw [pow_zero]; exact ⟨reg_one _, reg_one _, by simp⟩⟩
  neg_mem' := by
    rintro f ⟨n, s, t, hs, ht, hx, he⟩
    exact ⟨n, s, -t, hs, ht.neg, hx, by rw [map_neg, he, neg_mul]⟩
  add_mem' := by
    rintro f g ⟨n, s, t, hs, ht, hx, he⟩ ⟨m, u, v, hu, hv, hx', he'⟩
    refine ⟨n+m, s*u, t*u+s*v, ?_⟩
    rw [pow_add, map_add, map_mul, map_mul, map_mul, he, he']
    exact ⟨hs.mul hu, (ht.mul hu).add (hs.mul hv), mul_ne_zero hx hx', by
      rw [add_mul, mul_assoc, mul_left_comm _ g]⟩
  mul_mem' := by
    rintro f g ⟨n, s, t, hs, ht, hx, he⟩ ⟨m, u, v, hu, hv, hx', he'⟩
    refine ⟨n+m, s*u, t*v, ?_⟩
    rw [pow_add, map_mul, map_mul, he, he']
    exact ⟨hs.mul hu, ht.mul hv, mul_ne_zero hx hx', mul_mul_mul_comm ..⟩
  inv_mem' := by
    intro f h
    by_cases hf : f = 0
    · subst f; rwa [inv_zero]
    obtain ⟨n, s, t, hs, ht, hx, he⟩ := h
    exact ⟨n, t, s, ht, hs, he.symm ▸ mul_ne_zero hf hx, by rw [he, inv_mul_cancel_left₀ hf]⟩

lemma Big.ratioField_eq_top [CompactSpace X] [QuasiSeparatedSpace X]
    (h : Big L) : ratioField L = ⊤ :=
  top_unique fun f _ => h.ratio f

private lemma field_of_ratios {R F : Type} [CommRing R] [Field F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F))
    (E : Subfield F) (h : Algebra.IsAlgebraic E F)
    (hsub : ∀ x ∈ E, ∃ r, algebraMap R F r = x) : IsField R := by
  let e : R ≃+* (algebraMap R F).range :=
    RingEquiv.ofBijective (algebraMap R F).rangeRestrict
      ⟨fun _ _ hr => hinj (congrArg Subtype.val hr), RingHom.rangeRestrict_surjective _⟩
  let i : E →+* (algebraMap R F).range :=
    (algebraMap E F).codRestrict _ (fun x => hsub x x.property)
  let := (e.symm.toRingHom.comp i).toAlgebra
  have : IsScalarTower E R F :=
    .of_algebraMap_eq fun x =>
      congrArg Subtype.val (e.apply_symm_apply (i x)).symm
  have : Algebra.IsIntegral R F := Algebra.IsIntegral.tower_top E
  exact isField_of_isIntegral_of_isField hinj (Field.toIsField F)

private lemma exists_nonunit (halg : Algebra.IsAlgebraic (ratioField L) X.Fn)
    (x : X) (hx : x ≠ genericPoint X) :
    ∃ (n : ℕ) (s : X.Raw), (L^n).Reg s ∧ X.atGen s ≠ 0 ∧ ¬ IsUnit (s x) := by
  by_contra! bad
  have hfield : IsField (X.Os x) := by
    apply @field_of_ratios (X.Os x) X.Fn _ _ (X.instAlgebraOsFn x)
      (X.toFn_injective x) (ratioField L) halg
    rintro f ⟨n, s, t, hs, ht, nz, he⟩
    have r := (ht x).regular.mul ((hs x).regular_inv (bad n s hs nz))
    rw [mul_inv_cancel, regular_one, he, mul_assoc, mul_inv_cancel₀ nz, mul_one] at r
    exact r
  let := hfield.toField
  have eq := Scheme.pt.support_map (X.ptOs x) (X.toFn x)
  rw [Scheme.map_toFn, Scheme.support_ptFn, Scheme.pt.support_ptOs] at eq
  exact hx eq.symm

variable [CompactSpace X] [QuasiSeparatedSpace X]

theorem big_of_isAlgebraic (hq : QEff L)
    (halg : Algebra.IsAlgebraic (ratioField L) X.Fn) : Big L := by
  obtain ⟨U, ha, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  let I := {s : X.Raw // ∃ n : ℕ, (L^n).Reg s ∧ X.atGen s ≠ 0}
  obtain ⟨d, hd, h⟩ := hq
  obtain ⟨u, hu, hux⟩ := eff_iff_atGen.mp h
  have : Nonempty I := ⟨u, d, hu, hux⟩
  let Z := WithConstructibleTopology X
  let w : Z → X := fun z => z.ofTopology
  have bad : IsCompact ((w ⁻¹' U)ᶜ) := by
    apply IsClosed.isCompact
    apply IsOpen.isClosed_compl
    apply WithConstructibleTopology.isOpen_iff.mpr
    exact ha.isCompact.isOpen_constructibleTopology_of_isOpen U.isOpen
  let V (i : I) : Set Z := (w ⁻¹' (X.unitOpen i.val))ᶜ
  have ho : ∀ i, IsOpen (V i) := by
    rintro ⟨s, n, hs, _⟩
    apply WithConstructibleTopology.isOpen_iff.mpr
    change @IsOpen X (constructibleTopology X) (↑(X.unitOpen s) : Set X)ᶜ
    apply IsCompact.isOpen_constructibleTopology_of_isClosed _
      (X.unitOpen s).isOpen.isClosed_compl
    simpa only [compl_compl] using hs.isCompact
  have cover : (w ⁻¹' U)ᶜ ⊆ ⋃ i, V i := by
    intro z hz
    have ne : w z ≠ genericPoint X := fun e => hz (show w z ∈ U from e.symm ▸ hx)
    obtain ⟨n, s, hs, hsx, hs'⟩ := exists_nonunit halg (w z) ne
    apply Set.mem_iUnion.mpr
    exact ⟨⟨s, n, hs, hsx⟩, mt hs.mem_unitOpen.mp hs'⟩
  have dir : Directed (· ⊆ ·) V := by
    rintro ⟨s, n, hs, hsx⟩ ⟨t, m, ht, htx⟩
    refine ⟨⟨s*t, n+m, by rw [pow_add]; exact hs.mul ht, by
      rw [map_mul]; exact mul_ne_zero hsx htx⟩, ?_⟩
    suffices X.unitOpen (s*t) ≤ X.unitOpen s ⊓ X.unitOpen t from
      ⟨fun _ h hh => h (this hh).1, fun _ h hh => h (this hh).2⟩
    exact (X.unitOpen_mul ..).le
  obtain ⟨⟨s, n, hs, hsx⟩, hsU⟩ := bad.elim_directed_cover V ho cover dir
  have le : X.unitOpen s ≤ U := by
    intro x hx
    exact by_contra fun hn => hsU (a := .toTopology _ x) hn hx
  have as : IsAffineOpen (X.unitOpen s) := by
    simpa only [inf_eq_right.mpr le] using hs.isAffineOpen_inf ha
  refine ⟨n+d, by omega, s*u, by rw [pow_add]; exact hs.mul hu,
    ⟨genericPoint X, ?_⟩, by rw [Scheme.unitOpen_mul]; exact hu.isAffineOpen_inf as⟩
  exact (isUnit_iff_ne_zero (a := X.atGen (s*u))).mpr
    (by rw [map_mul]; exact mul_ne_zero hsx hux)

theorem big_iff :
    Big L ↔ QEff L ∧ Algebra.IsAlgebraic (ratioField L) X.Fn := by
  refine ⟨fun h => ⟨h.qEff, ?_⟩, fun h => big_of_isAlgebraic h.1 h.2⟩
  rw [h.ratioField_eq_top]
  exact ⟨fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : Subfield X.Fn))⟩

lemma Big.pull_algebraic [IsIntegral Y] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (h : Big L) (f : Y ⟶ X) [IsDominant f]
    (halg : letI := f.mapFn.toAlgebra; Algebra.IsAlgebraic X.Fn Y.Fn) :
    Big (f.lineMap L) := by
  apply big_of_isAlgebraic (h.qEff.pull f)
  let R := ratioField (f.lineMap L)
  have sub (x : X.Fn) : f.mapFn x ∈ R := by
    obtain ⟨n, s, t, hs, ht, hx, he⟩ := h.ratio x
    refine ⟨n, f.rawMap s, f.rawMap t, ?_⟩
    rw [← map_pow, f.atGen_rawMap, f.atGen_rawMap, he, map_mul]
    exact ⟨hs.pull _, ht.pull _, (map_ne_zero f.mapFn).mpr hx, rfl⟩
  let := f.mapFn.toAlgebra
  have : Algebra.IsAlgebraic X.Fn Y.Fn := halg
  let := (f.mapFn.codRestrict R sub).toAlgebra
  have : IsScalarTower X.Fn R Y.Fn := .of_algebraMap_eq (fun _ => rfl)
  exact Algebra.IsAlgebraic.tower_top (K := X.Fn) R

omit [CompactSpace X] [QuasiSeparatedSpace X] in
lemma not_big_one [Nontrivial X] {K : Type} [Field K]
    (π : X ⟶ Sp K) [IsProper π] : ¬ Big (1 : X.Line) := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  intro h
  obtain ⟨x, hx⟩ := exists_ne (genericPoint X)
  obtain ⟨n, s, hs, hsη, hsx⟩ := exists_nonunit (big_iff.mp h).2 x hx
  rw [one_pow] at hs
  obtain ⟨a, ha⟩ := Scheme.RegOn.exists_section (X := X) (U := ⊤)
    (hs.regOn _).scheme
  have hne : a ≠ 0 := fun e => hsη (show s (genericPoint X) = 0 by
    rw [← ha _ trivial, e, map_zero])
  let := (isField_of_universallyClosed K π).toField
  apply hsx
  rw [← ha _ trivial]
  exact (isUnit_iff_ne_zero.mpr hne).map _

end OAI.NumberTheory.Vojta.Geometry
