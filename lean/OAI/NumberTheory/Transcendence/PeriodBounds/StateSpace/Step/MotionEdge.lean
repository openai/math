module

import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Conjugation
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.ActionEdge
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionBase
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Independence
import OAI.Analysis.TensorNorm

/-!
# Edge constants
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

open Bond

theorem ActionEdgeFacts.of_prerequisites [GLBase] [RateLaw] [AmbientSpace.AmbientFacts] :
    ActionEdgeFacts where
  pair_mulVec g x := reCoords_mulVec g x
  compact := GLBase.compact
  moderate hg _ h := by
    have k := Real.le_exp_of_log_le h
    exact ⟨hg,
      fun _ _ => (Matrix.norm_entry_le_l2_opNorm ..).trans ((le_max_left ..).trans k),
      fun _ _ => (Matrix.norm_entry_le_l2_opNorm ..).trans ((le_max_right ..).trans k)⟩
  all_radii := by
    intro _ A _ _ t ι _ _ x hx g hg K
    obtain ⟨a,hx⟩ := hx
    obtain ⟨b,h⟩ := implement_rate (ι := ι) t.width a K
    let y n := A.anchor (box ι n) t.u
    let c n := dist (x.rho n) (y n) + dist (AmbientSpace.embed t (y n)) (x.act g).val
    -- As in IdentityClaim proof.
    refine Eventually.exists (f := atTop) ?_
    filter_upwards [cover_head b.delay c, eventually_ge_atTop b] with d head tail n p hp
    rcases lt_or_ge n b.delay with hn|hn
    · refine (dist_triangle _ (AmbientSpace.embed t (y n)) _).trans (le_trans ?_ (head n hn))
      dsimp only [c, y]
      rw [(AmbientSpace.isometry_embed _).dist_eq]
      exact add_le_add (by
        simpa only [y, A.run_anchor] using (dist_run p (x.rho n) (y n)).le) le_rfl
    · exact (h le_rfl hx (ready_one.mpr hn) hg p hp).trans (tail.2 n)

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
