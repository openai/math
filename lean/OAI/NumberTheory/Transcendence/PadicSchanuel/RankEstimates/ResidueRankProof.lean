module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ResidueRankStatement
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.JetRealization
import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.RankRealization
import OAI.NumberTheory.Transcendence.PadicSchanuel.TraceEstimates.TraceBounds

/-!
# Rank estimates for residue realizations

Combine the field-level rank estimates with the reduction of the model over
the active and dormant residue fields.
-/

noncomputable section
open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LocalJets FilteredTestSystem

variable {r : FilteredTestSystem} {I : Type} {c : GrowthScale I} {v : DiagramScale r c}
variable {s : ℝ} (S : ResidueRealization v s) {ρ : LogScale c.U}

private lemma ready (hρ : ∀ i, ρ.height i = c.k i ^ s)
    (hn : ∀ a, ContactJetData.Maps (moderatePlace ρ) (v.contactJetData false) a → Jet.HasTangentCorankBound (r.h - 1) a.G) :
    r.ResidueTraceRankBounds c.ramp ρ S.coor := by
  intro arc
  refine ⟨?_, ?_, ?_⟩
  · -- active at main scale
    have hr := ResidueScale.top S.mem
    obtain ⟨a, ha⟩ := v.reduce hr arc
    obtain ⟨h, A, hm, -, hplan, -⟩ := S.active hr ha
    rw [hm.eval_eq]
    cases arc
    · exact hplan.flare (v.τ_ne ha) _ (v.m_eq ha)
    · obtain ⟨w, hw⟩ := v.matching hr ha
      exact hplan.arc (v.τ_ne ha) hw.story_graph
  · -- dormant
    obtain ⟨ℓ, hm⟩ := S.dormant hρ arc
    rw [hm.eval_eq]
    exact JetRankData.traceBounds_zeroLifts ℓ arc
  · -- active at window scale; here we need narrowness
    rintro rfl
    have hr := ResidueScale.bottom S.mem hρ
    obtain ⟨a, ha⟩ := v.reduce hr false
    obtain ⟨h, A, hm, -, hplan, hA⟩ := S.active hr ha
    rw [hm.eval_eq]
    have hreg : (a.jetRankData false).Regular a.τ a.x a.t :=
      ⟨fun _ => rfl, rfl, v.x_ne hr ha, v.t_ne hr ha, hn a ha⟩
    exact hplan.window (v.τ_ne ha) hA _ hreg

public theorem ResidueRankEstimates.of_jetRealization (coder : Encoding.JetRealization) : ResidueRankEstimates := by
  intro inst p n L prime D z t tc P T d R hd hdR H r
  obtain ⟨g, hg⟩ := exists_program_residueRealization hd hdR H coder
  refine ⟨g, ?_⟩
  intro s F E
  obtain ⟨v, S, hn, hm⟩ := hg s F
  rw [funext (hm E)]
  exact ready S s.S_eq hn

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
