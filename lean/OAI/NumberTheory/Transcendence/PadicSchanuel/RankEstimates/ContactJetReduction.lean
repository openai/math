module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.JetRealization
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ContactJetData
public import OAI.NumberTheory.Transcendence.PadicSchanuel.TraceEstimates.JetRankTests

/-!
# Reduction of contact jets

Reduction to an active residue produces the jet rank data. Precision bounds on
the polynomial encoding ensure that the reduced jets agree with the prescribed
payloads on the selected coordinates.
-/

@[expose] public noncomputable section
open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open PolyAction LocalJets OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Calibration Encoding FilteredTestSystem MvPolynomial

variable {r : FilteredTestSystem}

namespace ContactJetData

variable {F : Type} [Field F] [CharZero F]

def jetRankData (a : ContactJetData r F) (arc : Bool) : r.JetRankData F (r.R - 1) where
  X := a.X
  T := a.T
  G := a.G
  m := a.m
  N := a.N arc
  q := a.q arc

lemma Match.story_graph {a : ContactJetData r F} {w : ArcJet r F} (h : a.Match w) :
    (a.jetRankData true).Graph a.τ a.ℓ w.W where
  vanish := w.no_constant
  arc j := by
    rw [map_sub, map_one]
    exact sub_eq_zero.mp (h.graph (r.sel j))
  restrict := h.N
  div := h.q

variable {I : Type} {u : Ultrafilter I} {p : RZ.Place (UltraGerm u ℂ) F}
variable {c : I → ContactJetData r ℂ} {a : ContactJetData r F}

lemma Maps.plan (h : Maps p c a) (arc o k) :
    MapsJetSeq p (fun i => ((c i).jetRankData arc).plan o k) ((a.jetRankData arc).plan o k) := by
  let t (_ : Unit) : ThetaLimit r.n := .t
  rcases k with (⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩) | j <;> cases o
  · exact (mono_maps h.X j.val).rename ThetaLimit.x
  · exact MapsJetSeq.zero
  · exact ((h.G j.1).mul (mono_maps h.X j.2.val)).rename ThetaLimit.x
  · exact MapsJetSeq.zero
  · exact (h.T.pow j.val).rename t
  · exact MapsJetSeq.zero
  · exact MapsJetSeq.zero
  · exact (h.T.pow j.val).rename t
  · exact (h.m.mul (h.T.pow j.val)).rename t
  · exact (h.T.pow j.val).neg.rename t
  · exact (h.N arc j).rename t
  · exact MapsJetSeq.zero
  · exact MapsJetSeq.zero
  · exact (h.q arc j).rename t
  · exact (mono_maps (fun l => ((h.X (.inr (r.sel l))).sub .one).neg) j.val).rename ThetaLimit.x
  · exact MapsJetSeq.zero

end ContactJetData

namespace InterpolationInput

variable (p : InterpolationInput r) (F : TorusCenters r.n) (arc : Bool)

local notation "a" => p.contactJetData F arc
local notation "read" => readout r.R (F.q arc true arc)
local notation "inT" => Jet.rename (fun _ => ThetaLimit.t (n := r.n))

private lemma read_x (f : MvPolynomial (Coord r.n) ℚ) :
    read (rename some f) = Jet.rename ThetaLimit.x (aeval (a).X f) := by
  rw [readout, aeval_rename]
  refine Eq.trans ?_
    (comp_aeval_apply (a).X ((Jet.rename ThetaLimit.x).restrictScalars ℚ) f).symm
  refine congrArg (fun x => aeval x f) (funext fun j => ?_)
  exact (Jet.rename_expCoordinate ThetaLimit.x tatePeriod (F.q arc true arc) j).symm

private lemma read_t (f : MvPolynomial Unit ℚ) :
    read (rename (fun _ => none) f) = inT (aeval (fun _ => (a).T) f) := by
  rw [readout, aeval_rename]
  refine Eq.trans ?_ (comp_aeval_apply (fun _ => (a).T) ((inT).restrictScalars ℚ) f).symm
  refine congrArg (fun x => aeval x f) (funext fun j => ?_)
  exact (Jet.rename_expCoordinate (fun _ => ThetaLimit.t) tatePeriod (F.q arc true arc) j).symm

private lemma read_X : read (X none) = inT (a).T := by
  simpa only [rename_X, aeval_X] using p.read_t F arc (X ())

private lemma extra_tag (t : r.Tag) :
    r.encodingShape.extra (.inl t) = Tag.extra r t := rfl

lemma plan_eq (o k) :
    ((a).jetRankData arc).plan o k =
      if r.encodingShape.extra k ≤ arc then read (p.jetPolynomials o k) else 0 := by
  have g (j) : (a).G j = aeval (a).X (p.f j) := rfl
  have m : (a).m = aeval (fun _ => (a).T) p.g ^ r.R := rfl
  rcases k with t | j
  case' inl => rw [extra_tag]; cases t <;> cases o
  case' inr => rw [PolylogEncodingShape.extra_inr]; cases o
  all_goals
    simp only [JetRankData.plan, jetPolynomials, g, m, ContactJetData.jetRankData, Tag.extra, ite_self,
      Bool.false_le, ↓reduceIte, Bool.false_eq_true,
      p.read_x, p.read_t, p.read_X, map_zero, map_pow, map_mul, map_neg, map_monoEval,
      map_sub, map_one, aeval_X, ← algebraMap_int_eq, aeval_map_algebraMap]
  all_goals cases arc <;> simp [ContactJetData.N_common, ContactJetData.q_common, cue_N, cue_q]

end InterpolationInput
end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
