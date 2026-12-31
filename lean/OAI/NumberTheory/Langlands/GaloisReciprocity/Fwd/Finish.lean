module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light.Gnomon
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pipeline
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.ForwardAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.ExactAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Wanted.Guarantee
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.ClearWeight
public import OAI.NumberTheory.Langlands.GeomAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.GlobalDescent
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Obtaining forward reciprocity from packet machinery

Recognize a matrix coefficient as a character up to scale
using a cofinite supply of its measurements. Use readings at prescribed primes too;
in synthesis these give a shared way to read simultaneous constituent returns
(via tagging; see Returns). This feeds the Rational case.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open GlobalLanglandsGroup PNT Light _root_.Filter Descent

variable [PeriodRings] {L : Type} [Group L] [TopologicalSpace L] [GalCompact L] [HasLoc L]

variable (L) in
structure Theater : Prop where
  supply : Supply
  samples : ExactTheorem
  slot : SlotResult
  pose : Pose.Weight
  tools : ∀ (B : Base) [B.Valid],
    ∃ (_ : B.R.NeutralTensor) (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) (_ : Stabilizers T.K) (_ : HasLoc T.K),
      T.Valid ∧ Pose.Stabilized T ∧ LocPlaced T.K ∧ LocCompatible T.K ∧
      LocSM1 T.K ∧ LocSmoothSM1 T.K ∧ Transfer T.K L

variable [GeoAPI] [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem] [IdealTheorem] [FrobeniusDensity] [ClearPNT]
  [LAG.SimpleEigenAPI] [SatakeAPI L]
  (r : ClosureHom ℚ ℚ) {ℓ : ℕ} [Fact ℓ.Prime] (ι : QpBar ℓ ≃+* ℂ)
  {X : FRep (QpBar ℓ) (AbsGal ℚ)}

private theorem single (w : Theater L) (geo : X.Geometric) (solo : Solo X)
    (D : Set (FinPlace ℚ)) (d : D.Finite)
    -- Optional holdout for recognition (not for the construction of the tape).
    (held : Set (FinPlace ℚ)) (f : held.Finite) :
    let Q := aut L r ι X
    X.Simple ∧ Q.Simple ∧ Satake ι X Q ∧ ∀ v ∉ D, X.Good v → ReadAt ι X Q v := by
  obtain ⟨a, c⟩ := Clear.for_simple (ι := ι) geo solo.1
  obtain ⟨P, hp, ⟨reg⟩, hf⟩ := w.supply c solo.1 D d
  obtain ⟨B₀, _, _, _, hsamples⟩ := w.samples P hp reg
  obtain ⟨B, _, hout⟩ := w.slot hp.sigValid hp.spectrum hsamples
  obtain ⟨_, T, _, _, _, st, _, _, _, _, _⟩ := w.tools B
  obtain ⟨n, γ, o, hc, hγ⟩ := w.pose T _ hp.sigValid hp.cofin hout
  let t : MatrixTape T.K := ⟨n, γ, o, hc⟩
  have plays (v) (hv : v.p ∈ P.sig.good) : t.Plays P.sig v := by
    intro x hx z hz j hj
    obtain ⟨p, hp⟩ := st.of_point v x hx
    exact hγ _ hv p z (hp z hz) j hj

  -- Recognize before consuming the readings on the held set.
  let out := { v | v.p ∈ P.sig.good } ∩ heldᶜ
  have co : out ∈ cofinite := inter_mem
    (FinPlace.ratEquiv.injective.tendsto_cofinite hp.cofin)
    (mem_cofinite.mpr (by simpa))

  obtain ⟨simple, sat, rem⟩ := prepare (t := t) L r solo c hf (by
      filter_upwards [co] with v hv using ⟨hv.1, plays v hv.1⟩)

  refine ⟨solo.1, simple, sat, fun v keep gv => ?_⟩
  have hv := (hf.good v).mpr ⟨keep, gv⟩
  exact rem.read hf hv (plays v hv)

variable [HasStaves] [Returns L] [LocSmoothSM1 L] [IndGeomAPI]

/-- Request finitely many primes to retain. -/
theorem finite_program (w : Theater L) (hx : X.Simple) (hg : X.Geometric)
    (s : Finset (FinPlace ℚ)) (good : ∀ v ∈ s, X.Good v) :
    let P := aut L r ι X
    P.Simple ∧ Satake ι X P ∧ ∀ v ∈ s, MatchAt ι X P v := by
  obtain ⟨F, _, _, f, T, W, ht, htg, hw, hi, hv, solos⟩ := HasStaves.part hx hg s good
  let a : MotionArc L r (f.comp r) := .incl L f rfl
  have geo (Y : FRep (QpBar ℓ) (AbsGal F)) (op : Y.OpenKer) :=
    (htg.tensor op.geometric).galInd f

  obtain ⟨simple, sat, Y, dim, op, goodY, useY⟩ :=
    Returns.launch (ι := ι) a matching_pair hx hg s s.finite_toSet ht htg hw hi hv
      (fun Y dim op => single r ι w (geo Y op) (solos Y dim op)
        s s.finite_toSet s s.finite_toSet)

  -- Now measure once to cover all the requested primes.
  obtain ⟨_, _, _, read⟩ := single r ι w (geo Y op) (solos Y dim op)
    ∅ Set.finite_empty s s.finite_toSet
  exact ⟨simple, sat, fun v h => useY v h (read v (by simp) (goodY v h))⟩

theorem finish (w : Theater L) : Wanted L := by
  constructor
  intro r _ _ ι _ hx hg
  exact finite_program r ι w hx hg

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
