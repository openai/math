module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Reference
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Blot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Weigh
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.ContactRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Caller
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Sonnet

/-!
# From serenades to short-profile comparisons
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections HeckeLFunctions Align ED Pairing Forms
open scoped CompactlySupported

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable {H : Harmonic L.ground.K} {w : Bay L.ground}
open scoped BenchKit
variable [ContinuousConstSMul L.ground.Z L.ground.Pt]
variable {f : L.Z} {p : C_c(L.CompactPt, ℝ)}
open Metering
open scoped PTensor
variable [L.BenchKit] [L.Running] [Division] [Algebra K0 B.k]
variable [Points B.k] [Points.FramesAPI B.k]
variable {m : Metering (L.groundKit H)}
variable [Pattern.CylRules L.ground.K]

local notation "K" => (L.groundKit H)

@[expose] public def Serenades (m : Metering (L.groundKit H)) (p : C_c(L.CompactPt, ℝ)) : Prop :=
  ∀ {w : Bay L.ground} (a b c : w.Disc),
    a.Inside b → b.Inside c → Brief (1/50) b.cc →
    ∀ (f : L.Z) t, crossProj H.quat t = -((2:ℝ)⁻¹ • graphOpR H b.cc) →
    ∀ (δ : ℝ), 0 < δ →
    Mission m w.S a.face c.face
      (graphMu b.cc • p - δ • p : C_c(L.CompactPt, ℝ))
      (-(graphMu b.cc • p) - δ • p : C_c(L.CompactPt, ℝ))
      f (spray H 0 1 t) (spray H 1 f t) δ

variable [L.ground.Places]
variable [L.ground.DivPull] [L.ground.OrbitRules] [L.ground.IntersectionRules]
  [T2Space L.ground.Pt]

public lemma shortRefs (weigh : ∀ w, Weigh w m) (h : Serenades m p) (hp : 0 ≤ p) :
    m.ShortRefs p := by
  refine ⟨1/50, by norm_num, fun {U} hu {f} hf S hs sub => ?_⟩
  obtain ⟨w,R,rfl,s,pos⟩ := reservation (G := L.ground) hu hs sub hf hp
  refine ⟨w.support,R.error,R.error_nonneg,R.pocket_error,?_⟩
  intro b brief foot t ht
  let d : w.Disc := ⟨_, ⟨Pattern.isCutoff_cutoff _ b.val.continuous
    brief.nn b.val.hasCompactSupport, brief.smooth⟩,foot.trans s⟩
  have e : rp K hu hf p b = R.due d (graphMu d.cc) := due_rp K R d
  rw [e,spray_rt]
  exact call R (weigh w) d (graphMu d.cc) _ _
    (fun x hx => pos x (foot hx))
    (fun a c ab bc => h a d c ab bc brief f t ht)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
