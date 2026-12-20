module

public import OAI.NumberTheory.Transcendence.Geo.QC.Comparison
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
import OAI.NumberTheory.Transcendence.Deep.PBC.Chow
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Coherent cohomology finiteness: the proper case

We extend `Geo.QC` (projective case) using a pointwise version of
Chow's lemma and a dévissage. Briefly:

* For `X` proper over a Noetherian ring, each point lifts to a
  scheme `Y` projective absolutely and over `X`.
* Push back a suitably twisted pullback of our coherent module `M`.
  By Serre vanishing and projective finiteness this is coherent
  with finite cohomology. And we have a map from `M`, with kernel
  contained at our point in the maximal ideal times `M`.
* This lets us argue by induction on cohomology degree,
  support, and thickness at a generic point.

Standard algebraic geometry, no claim of originality.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open Function Filter IsLocalRing

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Proper

universe u

open ModSh

/-! ## Local algebra -/

open scoped TensorProduct in
lemma kernel_le {R S M N : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {φ : R →+* S} [IsLocalHom φ] {v : M → N} (bc : IsBC φ v)
    {m : M} (h : v m = 0) :
    m ∈ maximalIdeal R • (⊤ : Submodule R M) := by
  let := φ.toAlgebra
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom φ)
  obtain ⟨e,he⟩ := bc.exists_equiv rfl
  have h₁ : (1 : S) ⊗ₜ[R] m = 0 := e.injective (by rw [he, h, map_zero])
  obtain ⟨g,hg⟩ := (Algebra.linearMap (ResidueField R) (ResidueField S))
    |>.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap (ResidueField R) (ResidueField S)).injective)
  let v' : S →ₗ[R] ResidueField R :=
    (g.restrictScalars R).comp (IsScalarTower.toAlgHom R S (ResidueField S)).toLinearMap
  have hv' : v' 1 = 1 := by
    simpa [v'] using LinearMap.congr_fun hg 1
  have hm := congrArg (v'.rTensor M) h₁
  rw [LinearMap.rTensor_tmul, hv', map_zero] at hm
  change (1 : R ⧸ maximalIdeal R) ⊗ₜ[R] m = 0 at hm
  have hz := congrArg (TensorProduct.quotTensorEquivQuotSMul M (maximalIdeal R)) hm
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero] at hz
  exact (Submodule.Quotient.mk_eq_zero _).mp hz

lemma thickness {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing S] [IsNoetherianRing S]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    (p : PrimeSpectrum R)
    (hp : p.asIdeal ∈ (Module.annihilator R M).minimalPrimes)
    [IsLocalization.AtPrime S p.asIdeal]
    (v : M →ₗ[R] N) [IsLocalizedModule p.asIdeal.primeCompl v] :
    Nontrivial N ∧ ∃ n : ℕ, maximalIdeal S ^ n ≤ Module.annihilator S N := by
  constructor
  · have := (Module.mem_support_iff (p := p)).mp
      ((Module.mem_support_iff_of_finite (M := M)).mpr hp.1.2)
    exact (IsLocalizedModule.linearEquiv p.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) v)
      |>.injective.nontrivial
  let I := Ideal.map (algebraMap R S) (Module.annihilator R M)
  have e : I.radical = maximalIdeal S :=
    (IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes S p.asIdeal _ hp).trans
      (IsLocalization.AtPrime.map_eq_maximalIdeal _ _)
  obtain ⟨n, hn⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  rw [← e]
  refine ⟨n, hn.trans <| Ideal.map_le_iff_le_comap.mpr ?_⟩
  rw [Module.comap_annihilator]
  intro a ha
  apply Module.mem_annihilator.mpr
  intro y
  obtain ⟨⟨x,b⟩,hx⟩ := IsLocalizedModule.surj p.asIdeal.primeCompl v y
  change (b : R) • y = v x at hx
  apply (IsLocalization.map_units S b).smul_left_cancel.mp
  rw [smul_zero, IsScalarTower.algebraMap_smul, smul_comm, hx, ← map_smul,
    Module.mem_annihilator.mp ha, map_zero]

variable {X : Scheme.{0}}

local instance (x : X) : IsLocalRing (X.𝒪 x) :=
  inferInstanceAs (IsLocalRing (X.presheaf.stalk x))

lemma some_thickness [IsLocallyNoetherian X] {M : ModSh X.𝒪} (hM : M.FP)
    {x : X} (hx : Nontrivial (M x)) :
    ∃ y : X, Nontrivial (M y) ∧ ∃ n : ℕ,
      maximalIdeal (X.𝒪 y) ^ n ≤ Module.annihilator (X.𝒪 y) (M y) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : M x)
  obtain ⟨s, hs, rfl⟩ := M.exists_regAt v
  obtain ⟨U, aff, xU, hU⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨{x | M.RegAt x s}, isOpen_iff_mem_nhds.mpr fun y h =>
      (show M.RegAt y s from h).eventually⟩) hs
  have ann_ne : Module.annihilator (X.𝒪.Sec U) (M.Sec U) ≠ ⊤ := by
    intro h
    have := Module.annihilator_eq_top_iff.mp h
    have sec : M.RegOn U s := fun _ h => hU h
    exact hv (congrArg (M.germ U x ⟨xU⟩) (Subsingleton.elim sec.sec 0))
  obtain ⟨⟨p, hp⟩⟩ := Ideal.nonempty_minimalPrimes ann_ne
  let w := aff.affineData
  let y := w.toSpec.symm ⟨p, hp.1.1⟩
  refine ⟨y, ?_⟩
  let := M.germModule U
  let := (X.𝒪.germ U y ⟨y.property⟩).toAlgebra
  have := (secModels_iff_loc w).mp (hM.qc.secModels aff) y
  have := w.loc y
  have := hM.qc.ft_iff.mp hM.ft _ aff
  have : IsScalarTower (X.𝒪.Sec U) (X.𝒪 y) (M y) :=
    .of_algebraMap_smul fun _ _ => rfl
  have : IsNoetherianRing (X.𝒪 y) :=
    inferInstanceAs (IsNoetherianRing (X.presheaf.stalk y))
  exact thickness (S := X.𝒪 y) (w.toSpec y)
    (by simpa [y]) (M.germLinear U y)

/-! ## Dévissage -/

open TopologicalSpace

def supportClosed {M : ModSh X.𝒪} (h : M.FP) : Closeds X :=
  ⟨{x | Nontrivial (M x)}, isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun x hx =>
    ((h.ft x).eventually_subsingleton (not_nontrivial_iff_subsingleton.mp hx)).mono
      fun _ hy => not_nontrivial_iff_subsingleton.mpr hy⟩

lemma drop {R M K : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup K] [Module R K]
    {I : Ideal R} {n : ℕ} (h : I ^ (n+1) ≤ Module.annihilator R M)
    (i : K →ₗ[R] M) (hi : Injective i) (hk : ∀ a, i a ∈ I • (⊤ : Submodule R M)) :
    I ^ n ≤ Module.annihilator R K := by
  intro r hr
  refine Module.mem_annihilator.mpr fun a => hi ?_
  rw [map_smul,map_zero]
  apply Submodule.smul_induction_on (p := fun m => r • m = 0) (hk a)
  · intro s hs m _
    rw [← mul_smul]
    rw [pow_succ] at h
    exact Module.mem_annihilator.mp (h (Ideal.mul_mem_mul hr hs)) _
  · intro x y hx hy; rw [smul_add, hx, hy, add_zero]

lemma devissage [IsNoetherian X]
    (P : ModSh.{0,0,u} X.𝒪 → Prop)
    (zero : ∀ M : ModSh.{0,0,u} X.𝒪, (∀ x : X, Subsingleton (M x)) → P M)
    (reduce : ∀ M : ModSh.{0,0,u} X.𝒪, M.FP → ∀ y : X, ∃ (K : ModSh.{0,0,u} X.𝒪) (i : K.Hom M),
      K.FP ∧ (∀ x, Injective (i x)) ∧
      (∀ a, i y a ∈ maximalIdeal (X.𝒪 y) • (⊤ : Submodule (X.𝒪 y) (M y))) ∧
      (P K → P M)) :
    ∀ M : ModSh.{0,0,u} X.𝒪, M.FP → P M := by
  suffices ∀ Z : Closeds X, ∀ (M : ModSh.{0,0,u} X.𝒪) (h : M.FP), supportClosed h = Z → P M from
    fun M h => this _ M h rfl
  intro Z
  induction Z using WellFoundedLT.induction with
  | ind Z ih =>
    intro M h he
    by_cases hz : ∀ x, Subsingleton (M x)
    · exact zero M hz
    obtain ⟨x, hx⟩ := not_forall.mp hz
    obtain ⟨y, hy, n, hn⟩ := some_thickness h (not_subsingleton_iff_nontrivial.mp hx)
    have yZ : y ∈ Z := he ▸ (show y ∈ supportClosed h from hy)
    clear hy hz hx x
    induction n generalizing M with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Module.annihilator_eq_top_iff] at hn
      exact (not_nontrivial_iff_subsingleton.mpr hn (show y ∈ supportClosed h by rwa [he])).elim
    | succ n ihn =>
      obtain ⟨K,i,hK,inj,mem,H⟩ := reduce M h y
      apply H
      have hZ : supportClosed hK ≤ Z := by
        rw [←he]
        intro x hx
        have : Nontrivial (K x) := hx
        exact (inj x).nontrivial
      rcases hZ.lt_or_eq with lt|eq
      · exact ih _ lt K hK rfl
      exact ihn K hK eq (drop hn (i y) (inj y) mem)

/-! ## Finiteness -/

variable {A : Type} [CommRing A] (f : X ⟶ Sp A)

def FinH (i : ℤ) (M : ModSh X.𝒪) : Prop :=
  letI := M.scalar f.spSections
  Module.Finite A (M.H i)

variable [IsNoetherianRing A]

lemma fin_ker {M N : ModSh X.𝒪} {i : ℤ} (v : M.Hom N) (ht : FinH f i N)
    (hc : FinH f (i-1) v.range.quotient)
    (hk : FinH f i v.ker.mod) :
    FinH f i M := by
  let α := f.spSections
  let := M.scalar α
  let := N.scalar α
  let := v.range.quotient.scalar α
  let := v.range.mod.scalar α
  let := v.ker.mod.scalar α
  have hr : FinH f i v.range.mod := Cx.finite_middle
    (v.range.shortExact.connLinear α (sub_add_cancel i 1))
    (v.range.subtype.HLinear α i) (v.range.shortExact.les.left _) hc ht
  let p := v.codRestrict v.range (fun _ x => ⟨x,rfl⟩)
  have es : ShortExact v.ker.subtype p := by
    refine ⟨fun _ => Subtype.val_injective, fun _ x => ?_, fun _ => ?_⟩
    · exact ⟨fun h => ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩,
        by rintro ⟨y,rfl⟩; exact Subtype.ext y.property⟩
    · rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩
  exact Cx.finite_middle (v.ker.subtype.HLinear α i) (p.HLinear α i) (es.les.mid _) hk hr

section
variable [IsNoetherian X] [X.IsSeparated] [IsProper f]

/-- Comparing into a module with finite cohomology. -/
lemma approx (i : ℤ) {M : ModSh.{0,0,u} X.𝒪} (hM : M.FP) (x : X) :
    ∃ (N : ModSh.{0,0,u} X.𝒪) (v : M.Hom N), N.FP ∧ FinH f i N ∧
      ∀ a, v x a = 0 → a ∈ maximalIdeal (X.𝒪 x) • (⊤ : Submodule (X.𝒪 x) (M x)) := by
  obtain ⟨Y,z,y,zx,hz,hzf⟩ := BoxProjective.lift_point f
    (K := X.residueField x) (X.fromSpecResidueField x)
  obtain ⟨b,rfl⟩ : x ∈ Set.range z :=
    ⟨y (closedPoint _), by
      change (y ≫ z) _ = _
      rw [zx]
      apply Scheme.fromSpecResidueField_apply⟩
  have := hz.isProjective
  have := hzf.isProjective
  obtain ⟨ι, _, g, _⟩ := IsProjective.embedding (f := z)
  let P := z.map𝒪.pullMod M
  have bc := z.map𝒪.isBC_unitMod M
  obtain ⟨n, hn⟩ := (compare_direct z g (bc.fp hM)).exists
  have gen := PSpace.generates_pull_X g
  obtain ⟨j, hu⟩ := gen.exists_isUnit b
  let Q := P.twist ((g.lineMap (PSpace.O1 ι))^n)
  have hQ : Q.FP := (bc.fp hM).twist _
  let v : ModSh.Map z.map𝒪 M Q :=
    (z.map𝒪.unitMod M).postcomp (P.smulMap _ ((gen.reg j).pow n))
  let N := z.map𝒪.pushMod Q
  refine ⟨N, v.transpose, Push.coherent hQ (z.map𝒪.isPush_counitMod Q), ?_, ?_⟩
  · have e : z.map𝒪.LiesOver (RingHom.id A) f.spSections (z ≫ f).spSections :=
      (z.comp_spSections f).symm
    let := N.scalar f.spSections
    let := Q.scalar (z ≫ f).spSections
    have := QC.FiniteFor.finite_H (QC.finite_projective (z ≫ f)) hQ i
    exact Module.Finite.equiv
      (LinearEquiv.ofBijective ((z.map𝒪.counitMod Q).HLinear e i) (hn i)).symm
  intro a ha
  have va : v b a = 0 := by
    rw [← v.counitMod_transpose]
    erw [ha,map_zero]
  have : IsLocalHom (z.map𝒪 b) :=
    inferInstanceAs (IsLocalHom (z.mapOs b))
  apply kernel_le (bc b)
  exact (hu.pow n).smul_left_cancel.mp (by rw [smul_zero]; exact va)

lemma step_fin (i : ℤ)
    (ih : ∀ M : ModSh.{0,0,u} X.𝒪, M.FP → FinH f (i-1) M) :
    ∀ M : ModSh.{0,0,u} X.𝒪, M.FP → FinH f i M := by
  apply devissage
  · intro M hz
    have bij := (0 : M.Hom M).bijective_H
      (fun x => ⟨fun _ _ _ => (hz x).elim .., fun a => ⟨0,(hz x).elim ..⟩⟩) i
    rw [ModSh.Hom.zero_H] at bij
    have : Subsingleton (M.H i) := ⟨fun _ _ => bij.1 rfl⟩
    let := M.scalar f.spSections
    exact inferInstanceAs (Module.Finite A (M.H i))
  intro M hM x
  obtain ⟨N,v,hN,ht,hm⟩ := approx f i hM x
  exact ⟨v.ker.mod, v.ker.subtype, ModSh.FP.ker v hM hN.qc,
    fun _ => Subtype.val_injective,
    fun a => hm _ a.property,
    fin_ker f v ht (ih _ (ModSh.FP.coker v hM.qc hN))⟩

lemma fin (i : ℤ) : ∀ M : ModSh.{0,0,u} X.𝒪, M.FP → FinH f i M := by
  induction h : i.toNat generalizing i with
  | zero =>
    refine step_fin f i fun M _ => ?_
    let := M.scalar f.spSections
    have : Subsingleton (M.H (i-1)) := M.H_neg (by omega)
    exact inferInstanceAs (Module.Finite A (M.H (i-1)))
  | succ n ih => exact step_fin f i (ih _ (by omega))

end

/-- Finiteness of coherent cohomology: proper case, Noetherian affine base. -/
public theorem finite_proper [IsProper f] : QC.FiniteFor f.spSections ModSh.FP := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have : X.IsSeparated := by
    constructor
    rw [← terminal.comp_from f]
    infer_instance
  intro M hM
  let := M.scalar f.spSections
  exact ⟨⟨0, fun _ => M.H_neg⟩, vanish_big hM.qc, fun i => fin f i M hM⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Proper
