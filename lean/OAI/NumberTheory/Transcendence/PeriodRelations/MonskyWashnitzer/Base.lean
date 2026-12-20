module
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Coefficients, ring of integers, fields, and base change

Entry point for our Monsky--Washnitzer cohomology. This file:
the commutative-algebraic setup shared by the varieties, models, and
weak completions.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

open Function

/-- Setup for rigid cohomology of smooth special schemes and for
specialization of de Rham cochains. For finite coefficients one may take
`O` a complete DVR with `Λ = O`. For an algebraic union of such fields, use
a DVR of definition `Λ` to control overconvergent sums. -/
structure Base where
  p : ℕ
  [prime : Fact p.Prime]
  Λ : Type
  [ringΛ : CommRing Λ]
  [domainΛ : IsDomain Λ]
  [dvr : IsDiscreteValuationRing Λ]
  [complete : IsAdicComplete (Ideal.span {(p : Λ)}) Λ]
  O : Type
  [ringO : CommRing O]
  [domainO : IsDomain O]
  [vr : ValuationRing O]
  [charO : CharZero O]
  ι : Λ →+* O
  ι_injective : Injective ι
  integral : ι.IsIntegral
  K : Type
  [fieldK : Field K]
  η : O →+* K
  frac : letI := η.toAlgebra; IsFractionRing O K
  k : Type
  [fieldk : Field k]
  [chark : CharP k p]
  σ : O →+* k
  σ_surjective : Surjective σ

namespace Base

attribute [instance] prime ringΛ domainΛ dvr complete ringO domainO vr charO fieldK fieldk
attribute [instance] chark

variable (B B' : Base)

open IsLocalRing

theorem p_ne_zero : (B.p : B.O) ≠ 0 := NeZero.ne _

theorem η_injective : Injective B.η := by
  let := B.η.toAlgebra
  have := B.frac
  exact IsFractionRing.injective B.O B.K

instance : CharZero B.Λ := B.ι.charZero

instance : CharZero B.K := (RingHom.charZero_iff B.η_injective).mp B.charO

theorem ker_σ : RingHom.ker B.σ = maximalIdeal B.O :=
  eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ B.σ_surjective)

theorem σ_eq_zero {a : B.O} : B.σ a = 0 ↔ a ∈ maximalIdeal B.O :=
  B.ker_σ ▸ RingHom.mem_ker.symm

theorem p_mem : (B.p : B.O) ∈ maximalIdeal B.O :=
  B.σ_eq_zero.mp ((map_natCast _ _).trans (CharP.cast_eq_zero B.k B.p))

instance : IsLocalHom B.ι :=
  B.integral.isLocalHom B.ι_injective

instance : Ring.DimensionLEOne B.O := by
  let := B.ι.toAlgebra
  have : Algebra.IsIntegral B.Λ B.O := ⟨B.integral⟩
  exact Ring.DimensionLEOne.of_isIntegral B.Λ B.O

variable {R : Type*} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]

theorem exists_dvd_pow {a b : R} (ha : a ≠ 0) (hb : b ∈ maximalIdeal R) :
    ∃ n : ℕ, a ∣ b ^ n := by
  suffices maximalIdeal R ≤ (Ideal.span {a}).radical by
    obtain ⟨n, hn⟩ := this hb
    exact ⟨n, Ideal.mem_span_singleton.mp hn⟩
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro I ⟨hm, hp⟩
  exact (eq_maximalIdeal (hp.isMaximal
    (mt (fun h => Ideal.span_singleton_eq_bot.mp (bot_unique (hm.trans h.le))) ha))).ge

theorem loc : letI := B.η.toAlgebra; IsLocalization.Away (B.p : B.O) B.K := by
  let := B.η.toAlgebra
  refine (IsLocalization.iff_of_le_of_exists_dvd _ _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero B.p_ne_zero)) ?_).mpr B.frac
  intro x hx
  obtain ⟨n, hn⟩ := exists_dvd_pow (nonZeroDivisors.ne_zero hx) B.p_mem
  exact ⟨_, ⟨n, rfl⟩, hn⟩

/-- Morphisms of bases. We allow a *finite* change of the DVR of definition,
so overconvergent cochains also work over algebraic unions. -/
structure Map where
  onΛ : B.Λ →+* B'.Λ
  onO : B.O →+* B'.O
  onK : B.K →+* B'.K
  onk : B.k →+* B'.k
  commι : onO.comp B.ι = B'.ι.comp onΛ
  commη : onK.comp B.η = B'.η.comp onO
  commσ : onk.comp B.σ = B'.σ.comp onO
  finite : onΛ.Finite

namespace Map

@[simps]
def id : B.Map B where
  onΛ := RingHom.id _
  onO := RingHom.id _
  onK := RingHom.id _
  onk := RingHom.id _
  commι := rfl
  commη := rfl
  commσ := rfl
  finite := RingHom.Finite.id _

variable {B B'} {B'' : Base}

@[simps]
def comp (g : B'.Map B'') (f : B.Map B') : B.Map B'' where
  onΛ := g.onΛ.comp f.onΛ
  onO := g.onO.comp f.onO
  onK := g.onK.comp f.onK
  onk := g.onk.comp f.onk
  commι := by rw [RingHom.comp_assoc, f.commι, ← RingHom.comp_assoc, g.commι, RingHom.comp_assoc]
  commη := by rw [RingHom.comp_assoc, f.commη, ← RingHom.comp_assoc, g.commη, RingHom.comp_assoc]
  commσ := by rw [RingHom.comp_assoc, f.commσ, ← RingHom.comp_assoc, g.commσ, RingHom.comp_assoc]
  finite := g.finite.comp f.finite

@[ext]
theorem ext {f g : B.Map B'} (h : f.onO = g.onO) : f = g := by
  have hΛ : f.onΛ = g.onΛ := by
    ext x
    apply B'.ι_injective
    show (B'.ι.comp _) x = (B'.ι.comp _) x
    rw [← f.commι, ← g.commι, h]
  have hK : f.onK = g.onK := by
    let := B.η.toAlgebra
    have := B.frac
    apply IsLocalization.ringHom_ext (nonZeroDivisors B.O)
    change f.onK.comp B.η = g.onK.comp B.η
    rw [f.commη, g.commη, h]
  have hk : f.onk = g.onk := by
    ext x
    obtain ⟨x, rfl⟩ := B.σ_surjective x
    show (f.onk.comp B.σ) x = (g.onk.comp B.σ) x
    rw [f.commσ, g.commσ, h]
  cases f; cases g
  congr

variable (f : B.Map B')

theorem commι_apply (x : B.Λ) : f.onO (B.ι x) = B'.ι (f.onΛ x) :=
  RingHom.congr_fun f.commι _

theorem commη_apply (x : B.O) : f.onK (B.η x) = B'.η (f.onO x) :=
  RingHom.congr_fun f.commη _

theorem commσ_apply (x : B.O) : f.onk (B.σ x) = B'.σ (f.onO x) :=
  RingHom.congr_fun f.commσ _

include f in
theorem p_eq : B.p = B'.p := by
  apply CharP.eq B.k B.chark
  constructor
  intro n
  rw [← f.onk.injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff B'.k B'.p]

theorem onO_injective : Injective f.onO := by
  intro x y h
  apply B.η_injective
  apply f.onK.injective
  rw [f.commη_apply, f.commη_apply, h]

instance : IsLocalHom f.onO := by
  apply ((local_hom_TFAE _).out 1 4).mpr
  intro x hx
  change f.onO x ∈ maximalIdeal B'.O
  rwa [← B'.σ_eq_zero, ← f.commσ_apply, map_eq_zero, B.σ_eq_zero]

end Map

/-- The case with a single complete DVR. -/
def ofDVR (p : ℕ) [Fact p.Prime] (O K k : Type)
    [CommRing O] [Field K] [Field k]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (Ideal.span {(p : O)}) O]
    [Algebra O K] [IsFractionRing O K] [CharP k p]
    (σ : O →+* k) (hσ : Surjective σ) : Base where
  p := p
  Λ := O
  O := O
  ι := RingHom.id _
  ι_injective := fun _ _ h => h
  integral := (RingHom.Finite.id _).to_isIntegral
  K := K
  η := algebraMap O K
  frac := by
    rw [Algebra.algebra_ext (algebraMap O K).toAlgebra inferInstance (fun _ => rfl)]
    infer_instance
  k := k
  σ := σ
  σ_surjective := hσ

end Base
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
