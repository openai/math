module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Limit
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.EtalePurity
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleOrientation
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LocalComponents
import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb

/-!
# Instantiating the proof of Frobenius purity
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity

universe u v w

open SFT CycleClass
open Deep.Weil.Profile SpecCycle
open Deep.Weil (Profile amp)
open Deep.Weil.Pencil hiding Geometry

open FinitePlaces.EtaleRealization Arith.Local
variable {k : Type} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
variable (σ : ℚ_[ℓ] →+* ℂ)

lemma exciseC [EtExcision.{0}] [Finiteness] (hl : (ℓ : k) ≠ 0) :
    Excise ((etaleQ k ℓ).extend σ) := by
  have := exciseZ hl
  have : Excise (etaleQ k ℓ) := by
    apply Excise.transfer (etaleZ.extToQ _ _)
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  apply Excise.transfer ((etaleQ k ℓ).extIncl σ _)
  let := σ.toAlgebra
  change (algebraMap ℚ_[ℓ] ℂ).Flat
  rw [RingHom.flat_algebraMap_iff]
  infer_instance

attribute [local instance] IsProjective.isProper

lemma cutWL [WeakLefschetz] (hk : FF k) (hl : (ℓ : k) ≠ 0)
    {X Y : SchFT k} {d} (hx : Face X d) (g : Y ⟶ X) (cut : AffineCut g) :
    IsWL ℓ d g.hom := by
  have := hx.sp.2
  have := cut.closed
  let U : X.X.Opens := g.hom.ker.support.compl
  have : IsAffine U := cut.affine
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension d) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : SmoothOfRelativeDimension d (U.ι ≫ X.π) :=
    IsZariskiLocalAtSource.comp hx.dim _
  exact WeakLefschetz.wl hk X.π d g.hom U.ι (by
    simp [U]; rw [Scheme.Hom.support_ker, g.hom.isClosedEmbedding.isClosed_range.closure_eq]) hl

variable [EtaleOrientation] [WeakLefschetz] [Finiteness] [ScalarThm.{1,1}] [CycleThm.{1}]

lemma skyC (hk : FF k) (hl : (ℓ : k) ≠ 0) : FrobeniusProfile ((etaleQ k ℓ).extend σ) := by
  let E := (etaleQ k ℓ).extIncl σ (fun _ => True)
  have bc X (i : ℤ) := E.isBC (X:=X) trivial i
  have zero (X : SchFT k) (i : ℤ) (h : Subsingleton ((etaleQ k ℓ).g X i)) :
      Subsingleton (((etaleQ k ℓ).extend σ).g X i) := by
    have e : (LinearMap.id : Module.End ℂ (((etaleQ k ℓ).extend σ).g X i)) = 0 :=
      (bc X i).ext (fun x => by rw [h.elim x 0]; simp)
    exact ⟨fun x y => (DFunLike.congr_fun e x).trans (DFunLike.congr_fun e y).symm⟩
  obtain ⟨z⟩ := EtBasis.nonempty hl
  constructor
  · exact (etaleQ.law ..).extend σ
  · exact ⟨_,_,(etaleQ.strong z).extend σ⟩
  · intro X _ i
    have : Module.Finite ℚ_[ℓ] ((etaleQ k ℓ).g X i) :=
      (Finiteness.proper X.π hl).finiteQ i
    exact (bc X i).finite
  · exact fun X _ hi => zero X _ (negQ hi)
  · intro X _
    obtain ⟨b,h⟩ := (Finiteness.proper X.π hl).bddQ
    exact ⟨b,fun i hi => zero X i (h i hi)⟩
  · intro X Y d hx g cut i hi
    have w := cutWL hk hl hx g cut
    have sq x := (E.pull trivial trivial g i x).symm
    refine ⟨IsBC.map_injective _ _ (bc X i) (bc Y i) sq (w.injQ hi) ?_,
      fun hj => IsBC.map_surjective _ _ (bc Y i) sq (w.bijQ hj).2⟩
    let := σ.toAlgebra
    exact RingHom.flat_algebraMap_iff.mpr inferInstance

variable [FixedPointThm.{1}] [Geometry] [EtExcision.{0}]

theorem et_purity (p : ℕ) [Fact p.Prime] [FFAlg k] [CharP k p] (hne : p ≠ ℓ) :
    (etaleQ k ℓ).PureFrob p := by
  have hk : FF k := by
    intro x
    obtain ⟨n,hn,e⟩ := (highly_pos.and
      (MotivicAction.tendsto_near.mp (tendsto_iterateFrobenius k p) x)).exists
    exact ⟨p^n,one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne',by
      simpa [iterateFrobenius_def] using e⟩
  have hl := CharP.cast_ne_zero_of_ne_of_prime k Fact.out hne
  have sky (σ) := skyC σ hk hl
  have ex (σ) := exciseC σ hl
  exact purity p _ (stdEmb ℓ)

theorem assemblyStep : EtPure where
  pure p _ _ _ h := et_purity p h
