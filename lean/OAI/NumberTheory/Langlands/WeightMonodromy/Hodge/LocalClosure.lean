module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.LocalAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Rules
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.Tower.JensenClosure
import OAI.ArithmeticGeometry.Langlands.Adic.MotionClosure
import OAI.ArithmeticGeometry.Langlands.Adic.AxClosure
import OAI.NumberTheory.Langlands.Period.Canonical.InterpolationClosure
import OAI.ArithmeticGeometry.Langlands.Sen.CC.CCClosure
import OAI.NumberTheory.Langlands.Tower.MoveProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Scene
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.ChordProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.TemplateProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.MovementProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.CleaningProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.ExtractionProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Games

/-!
# Padé closure

The local implications for a given arithmetic arsenal, using the
conflict theorem for that arsenal.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open ArithmeticGeometry.Langlands

open Pole Sen.CC FF
open scoped Analysis.Langlands.MNA

open scoped Canonical Period.Canonical

attribute [local instance]
  Tower.moveAPI Tower.jensenDisc Adic.motionFinal sceneAPI Adic.axTransportFinal

private theorem pole_results
    {a : Arsenal} {p : ℕ} [Fact p.Prime] [ClashAPI a (trialRules p)]
    (B : Blocks p) (hw : TestedW a B) :
    B.localRep.DRAdmissible (.id _) ∧
      (TestedE a B → B.localRep.DdRFil (.id _) 1 = ⊥) := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  let b : Band p := ⟨3/4, by norm_num, by norm_num, by linarith⟩
  have hc : Continuous (ρQ B) :=
    continuous_matrix fun i j => continuous_subtype_val.comp
      ((B.continuous i j).comp (localPlace p).galMap.continuous)
  have hi (g) : ‖ρQ B g‖ ≤ 1 :=
    (Matrix.norm_le_iff zero_le_one).mpr fun i j => (B.ρ (here g) i j).property
  have cc := Sen.CC.api p
  obtain ⟨F,D,hm,hcrit,hcompat⟩ := cc.exists_frame b _ hc hi
  have E : Extraction p := extraction cleaning
  have move := movement hm (cc.boundary b) hc hi
  have hs : D.Semisimple := by
    by_contra h
    exact failureW E move hw (templatesW F D hcompat (chords D) h)
  refine ⟨hcrit.dr hs, fun he => hcrit.fil hs ?_⟩
  by_contra h
  exact failureE E move he (templatesE F D hcompat (chords D) hs h)

public theorem localAPI (a : Arsenal)
    (h : ∀ (p : ℕ) [Fact p.Prime], ClashAPI a (trialRules p)) :
    LocalAPI a := by
  constructor
  · intro p _ B hw
    have := h p
    exact (pole_results B hw).1
  · intro p _ B hw
    have := h p
    exact (pole_results B hw).2

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
