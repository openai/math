module

public import OAI.NumberTheory.Langlands.AwayWeightsPurity
public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy
public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeConsequences
public import OAI.NumberTheory.Langlands.LocalWDAPI
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.WD.PureOps

/-!
# Weight readouts on geometric representations
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Exact

open FRep

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
variable {F : Type} [Field F] [NumberField F]
variable {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)}

lemma weight_good (h : X.Geometric) (w : ℤ) {v : FinPlace F} (hv : X.Good v)
    (hp : (X.wd v).Pure w) : X.WeightAt v w := by
  have u := (WD.pureFor_of_N_eq_zero (h.wd_unramified hv).1).mp hp
  unfold Weighs at u
  rw [h.wd_roots_frob hv, LocalWeil.q_eq, FinPlace.resCard_comp] at u
  exact u

variable [GlobalWeightMonodromy]

lemma simple_readout (h : X.Geometric) (s : X.Simple) :
    ∃ w : ℤ, X.arithWeight = w ∧ ∀ v, X.Good v → X.WeightAt v w := by
  obtain ⟨w, hw⟩ := (_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.weight h).weight_int s
  refine ⟨w, hw, fun v hv => weight_good h w hv ?_⟩
  simpa [hw] using ((_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace h v).pure s).pure

variable [GoodPrimeConsequences]

omit [LocalWDTheory] in
lemma pure_of_goodWeight (h : X.Geometric) (w : ℤ) (hw : X.GoodWeight w) (v : FinPlace F) :
    (X.wd v).Pure w :=
  ((_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace h v).common (fun Y s e => by
    exact_mod_cast (GoodPrimeConsequences.goodWeight_iff h).mp hw Y s e)).pure

end OAI.NumberTheory.Langlands.WeightMonodromy.Exact
