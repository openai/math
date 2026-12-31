module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.EncoreGala
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Serenade
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileDegree
import OAI.NumberTheory.Langlands.Profile.MeanOps

/-!
# Reprise at a height level
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open HeckeLFunctions Align ED Pairing Forms
open scoped CompactlySupported PTensor

variable [Division] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable [SecondCountableTopology T.K] {L : T.Level}
open scoped BenchKit
variable [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable [L.BenchKit] [L.Running]

@[expose] public def Encores (m : Metering (L.groundKit L.harmonic)) : Prop :=
  ∀ {S F U p q f t δ}, Fest L.seat S F U p q f t δ →
    Mission m S F U (p - q) (-p - q) f
      (spray L.harmonic 0 1 t) (spray L.harmonic 1 f t) δ

variable {m : Metering (L.groundKit L.harmonic)}
variable [L.CompactLaws]

omit [Division] [HaveHeightSpectrum] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k] [L.BenchKit] [L.Running] in
lemma note_eq (p : Nat.Primes) (r : ℝ) :
    L.note p r = ⇑(r • L.cycleUnit p) := by
  ext x
  change _ = r * L.cycleUnit _ x
  rw [note,cycleUnit_apply]
  split <;> simp

omit [L.CompactLaws] [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k] [L.BenchKit] [L.Running] in
lemma mean_graph {w : Bay L.ground} (b : w.Disc) :
    (b.face.toProfile.mean L.heightRep).restrictScalars ℝ = graphOpR L.harmonic b.cc := by
  refine ContinuousLinearMap.ext (fun x => ?_)
  change b.face.toProfile.mean L.heightRep x = _
  rw [graphOpR_apply, Profile.mean_apply']
  rfl

variable [L.Gala]

lemma serenades (h : Encores m) (p : Nat.Primes) : Serenades m (L.cycleUnit p) := by
  intro w a b c ab bc brief f t ht δ d
  have short : Flash b.face := by
    unfold Flash; rw [← b.supp]; exact brief.short
  have pay : L.Pays t b.face.toProfile := by
    unfold Pays; rw [mean_graph]; exact ht
  have event := Gala.plays p a.prof b.prof c.prof ab.margin bc.margin short c.fits pay f d
  have cost : b.face.toProfile.mass = graphMu b.cc := by rw [graphMu_apply]; rfl
  rw [note_eq,note_eq,cost] at event
  exact h event

public lemma encores_refs [ContinuousConstSMul L.ground.Z L.ground.Pt]
    [Pattern.CylRules L.ground.K] [L.ground.Places] [L.ground.DivPull]
    [L.ground.OrbitRules] [L.ground.IntersectionRules] [T2Space L.ground.Pt]
    (h : Encores m) (w : ∀ s, Weigh s m) :
    m.Refs L.divDeg := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  refine ⟨_,L.divDeg_unit p,shortRefs w (serenades h p) ?_⟩
  intro x
  change 0 ≤ L.cycleUnit p x
  rw [cycleUnit_apply]; split <;> simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
