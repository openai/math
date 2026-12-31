module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelSt
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Priced
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.CrossMap
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.WireProof

/-!
# Constructing level stable maps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open _root_.CategoryTheory Forms

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L M : T.Level)

/-- Wire score coherence input. -/
structure Inflates (h : L ≤ M) : Prop where
  rat {X Y : B.R.NG} {f : Mor X Y} :
    L.wires.score.rat f → M.wires.score.rat f
  tr (z : M.Z) {X Y : B.R.NG} {f : Mor X Y} (hf : L.wires.score.rat f) :
    M.wires.score.tr z f =
      L.wires.score.tr (TimeGroup.map (projOfLE h) z) f

namespace Inflates

variable {L M} [L.CoreScores] [M.CoreScores] {h : L ≤ M} (hi : L.Inflates M h)
include hi

lemma scores {x} (hx : L.score.rat x) :
    M.score.rat x ∧ M.score.height x = L.score.height x ∧
      ∀ z, M.score.tr z x = L.score.tr (TimeGroup.map (projOfLE h) z) x := by
  obtain ⟨w, f, rfl⟩ := L.frame_good.toSound.cover x
  have hf := (L.frame_good.pres w).rat_iff.mp hx
  have hg := hi.rat hf
  refine ⟨(M.frame_good.pres w).rat_iff.mpr hg, ?_, fun z => ?_⟩
  · exact ((M.frame_good.pres w).height hg).trans ((L.frame_good.pres w).height hf).symm
  · rw [(L.frame_good.pres w).tr _ hf, ← hi.tr z hf]
    exact (M.frame_good.pres w).tr _ hg

variable [Points B.k] [L.Stable] [M.Stable]

lemma incl [Points.HeightAPI B.k] (p : L.opMeter.Priced) (q : M.opMeter.Priced) :
    L.Incl M (stIncl h) := by
  obtain ⟨_, _⟩ := p
  obtain ⟨_, _⟩ := q
  have ht : L.opMeter.Through M.opMeter 1 id := {
    nonneg := zero_le_one
    one := rfl
    mul := fun _ _ => rfl
    rat := fun hx => (hi.scores hx).1
    bound := ⟨0, fun x hx => by
      change |M.score.height x - 1 * L.score.height x| ≤ 0
      rw [(hi.scores hx).2.1, one_mul, sub_self, abs_zero]⟩ }
  obtain ⟨g,hg,hv⟩ := ht.liftSt (d := B.model) (e := B.model) zero_lt_one
    L.score.meter_compatible
    (fun ρ _ => ⟨ρ, fun _ => rfl⟩) _ _ B.pool.fork.apart
    (fun _ _ => rfl) (fun _ _ => rfl)
  exact stIncl_of h ⟨g, (by simpa using hg), fun hr => hv hr (fun _ => rfl)⟩

lemma pull (hj : L.Incl M (stIncl h)) (z : M.Z) (x) :
    M.stPull z (stIncl h x) = stIncl h (L.stPull (TimeGroup.map (projOfLE h) z) x) := by
  let w := TimeGroup.map (projOfLE h) z
  refine closure_minimal ?_
    (isClosed_eq ((M.stPull z).continuous.comp (stIncl h).continuous)
      ((stIncl h).continuous.comp (L.stPull w).continuous)) (L.opMeter.dense_v B.model x)
  rintro _ ⟨A,ρ,hr,p,rfl⟩
  rw [Set.mem_ofPred, Function.comp_apply, Function.comp_apply, hj.v hr,
    L.score.stPull_v w hr (L.score.translate_apply w hr), hj.v (L.score.translate_rat w hr)]
  exact M.score.stPull_v _ (fun a => (hi.scores (hr a)).1)
    (fun a => ((hi.scores (hr a)).2.2 z).symm) p

end Inflates

variable [Points B.k] [Points.HeightAPI B.k]

lemma stable_of [L.CoreScores] [Points.AccessAPI B.k]
    (hp : L.opMeter.Priced)
    (hw : ∀ X, 0 < L.wires.size X → (L.wires.meter X).Priced) :
    L.Stable := by
  obtain ⟨h1,h2⟩ := hp
  refine ⟨L.score.hasSt, L.score.hasStPull, ?_⟩
  exact @Wires.Frame.Good.wireStable _ _ _ _ _ _ _ _ _ _ _ _
    (inferInstanceAs (Scores.Play B.model L.score)) h1 h2 _ L.frame_good
    (fun X h => (hw X h).regular) (fun X h => (hw X h).carries)

lemma coherentSt_of [∀ L : T.Level, L.CoreScores] [∀ L : T.Level, L.Stable]
    (p : ∀ L : T.Level, L.opMeter.Priced)
    (hi : ∀ {L M : T.Level} (h : L ≤ M), L.Inflates M h) :
    T.CoherentSt where
  mono h _ hx := ((hi h).scores hx).1
  wire_mono h := (hi h).rat
  incl h := (hi h).incl (p _) (p _)
  pull h := (hi h).pull ((hi h).incl (p _) (p _))
