module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSaturationAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Stage
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.SharpTest.OptimizeStage

/-!
# Saturation theorem

Given fixed renewal and the arithmetic sharp test, prove the saturation API:
the sharp test supplies precisely four estimates to optimize against
wave profiles.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Renewal ArithmeticIntersections Arith ED
open scoped InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {c : Bool} {ι : Type} [Fintype ι]

omit [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] in
private theorem list (e : ι → m.height s c) :
    ∃ (u : (ι → ℂ) →ₗ[ℂ] m.height s c) (X : ι → ι → ℂ), u ∘ X = e := by
  classical
  exact ⟨Fintype.linearCombination ℂ e, fun i => Pi.single i 1,
    funext (by simp [Fintype.linearCombination_apply, Pi.single_apply])⟩

private theorem matches_stage (N : FixedClaims l m s)
    {d e : Type} [Fintype d] [Fintype e]
    {u : (d → ℂ) →ₗ[ℂ] m.height s c}
    {F : Parade P L G d} (hf : F.Realizes l m s u)
    (v : (e → ℂ) →ₗ[ℂ] m.height s c) :
    ∃ A, Stage l m s (m.heightRep s c) u v F A ∧ ∀ y, s.vec A y = v y := by
  obtain ⟨A,ha,he,hw⟩ :=
    N.ambient c ((m.height s c).subtype.comp v) (fun y => (v y).property)
  rw [← he] at hw
  have hv (y) : s.vec A y = v y := congrArg (fun f => f y) he
  refine ⟨A, ⟨hf.toValid,hf.shift_eq,ha,hw,?_⟩, hv⟩
  intro w g hg hp x y
  dsimp only
  rw [← real_inner_smul_left, ← Complex.coe_smul, hf.vec _ hg hp, hv]
  rfl

private theorem tests (H : SharpTest l m s) (N : FixedClaims l m s)
    {d : Type} [Fintype d]
    {u : (d → ℂ) →ₗ[ℂ] m.height s c}
    {F : Parade P L G d} (hf : F.Realizes l m s u)
    {w} (hw : 0 < w)
    {X : ι → d → ℂ} (he : Orthonormal ℝ (u ∘ X)) :
    Tests (m.heightRep s c) l.RegularLSC l.slotCost (m.height s c).subtypeₗᵢ s.skew
      (coeffs u (s.vomega (F.domain w) (F.T w)) X) (u ∘ X) := by
  intro p hp v₀
  obtain ⟨v,Y,rfl⟩ := list v₀
  obtain ⟨A,h,hv⟩ := matches_stage N hf v
  have ht := H.test h hw hp X he Y
  have e : (m.height s c).subtypeₗᵢ ∘ v ∘ Y = s.vec A ∘ Y :=
    funext fun i => (hv (Y i)).symm
  rw [e]
  exact ht

public theorem saturate (H : SharpTest l m s) (N : FixedClaims l m s) :
    SaturationClaims l m s c where
  good e he hw i := by
    obtain ⟨u,X,rfl⟩ := list e
    obtain ⟨F,hf⟩ := N.parade u
    exact (tests H N hf zero_lt_one he).good (m.unitary_heightRep s c) hw he i
  omega {_} _ e he hw {d} _ {v} {F} hf hcover x y hx {w} hw' := by
    change ∀ i, ∃ x, v x = e i at hcover
    choose X hX using hcover
    obtain rfl : v ∘ X = e := funext hX
    have ht := tests H N hf hw' he
    have hp := H.elastic (m.heightRep s c) v hf.toValid hf.shift_eq hw'
    refine hp.matchesSkew s.skew (m.height s c).subtypeₗᵢ (v ∘ X) he X
      (fun _ => rfl) (fun i => ?_) x y hx
    simpa only [map_one, one_apply_eq_self, SkewOp.L_j] using
      ht.actions (m.unitary_heightRep s c) hw he .j 1 i

public theorem SaturationAPI.of_stage [FixedAPI] [StageAPI] : SaturationAPI where
  claims ec h hs _ := saturate (StageAPI.sharp h hs) (FixedAPI.claims ec h hs)

end OAI.NumberTheory.Langlands.FundamentalCurve
