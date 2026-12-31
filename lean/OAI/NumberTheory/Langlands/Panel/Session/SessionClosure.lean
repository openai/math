module

public import OAI.NumberTheory.Langlands.Panel.Session.SessionAPI
import OAI.NumberTheory.Langlands.Panel.Session.SessionSpec
import OAI.NumberTheory.Langlands.Panel.SessionIndependent
import OAI.NumberTheory.Langlands.Panel.Session.SessionLink
import OAI.NumberTheory.Langlands.SessionSublattice
import OAI.NumberTheory.Langlands.Panel.Session.SessionBasic
import OAI.NumberTheory.Langlands.Grading.Copies
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.NumberTheory.Langlands.Panel.PanelSplitProof

/-! Closure for session and movement APIs. -/

namespace OAI.NumberTheory.Langlands.Panel.Session

attribute [local instance] bookAPI splitAPI

public theorem api : API := api_of_panel

attribute [local instance] api

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type} (S : Session U Ω)

private theorem copies_single {Y : ∀ i, S.C i} (hY : S.Suitable Y)
    {κ : τ → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]
    (G : ∀ i, Grading (S.X i) (Y i) (κ i)) :
    S.Copies G S.triv (S.focus Y hY).triv := by
  intro ε hp
  refine .of_forall fun i => ?_
  have hb : (G i).Blockwise (Split.single _ ()) (Split.single _ ()) :=
    fun _ => RelA.blockwise_single _ _
  exact hb.copies.mono hp.le

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

private theorem ops_impl : S.Ops := by
  constructor
  · exact S.rigid_gate
  · intro z
    rw [← S.clean_triv.constant_turn]
    exact S.clean_triv.one_turn z
  · intro e d z
    rw [← S.clean_triv.constant_turn, ← S.clean_triv.constant_turn, ← S.clean_triv.constant_turn]
    exact S.clean_triv.mul_turn (fun i _ => e i) (fun i _ => d i) z
  · intro _ _ _ h; exact h.rigid_turn
  · intro _ _ _ h; exact h.constant_turn
  · intro _ _ _ h; exact h.mul_turn
  · intro _ _ L hL _ _ M hM f hf e z
    have ht := (follows_refine hL hM hf).turn e z
    rw [CutSeq.Ray.stays_act,CutSeq.Ray.stays_act] at ht
    exact ht
  · intro _ _ _ h _ hx; exact h.turn_mark hx
  · intro _ _ _ h; exact h.cone
  · intro _ _ _ h; exact h.closed
  · intro _ _ L hL _ _ M hM f hf z hz
    have ht := (follows_refine hL hM hf).split hz
    rw [CutSeq.Ray.stays_act] at ht
    exact ht
  · intro _ _ _ h _ hx; exact h.split hx
  · intro _ _ _ h e _ hz; exact h.turn_split e hz
  · intro _ _ _ h G _ hz hg _ he; exact h.split_independent G hz hg he
  · intro _ hY _ hr; exact hr.rigid hY
  · intro _ hY _ hr; exact (follows_convey hr hY S.clean_triv).carries
  · intro _ hY _ hr _ _ _ hL; exact (follows_convey hr hY hL).tracks
  · intro _ _ _ _ G; exact S.grade_suitable G
  · intro _ hY _ _ _ G; exact S.grade_sound hY G
  · intro _ hY _ _ _ G
    exact (follows_grade S.clean_triv (clean_triv _) (S.copies_single hY G)).carries
  · intro _ hY _ _ _ G _ _ _ hL _ hM hc; exact (follows_grade hL hM hc).tracks

public theorem moves : Moves where
  ops S := ops_impl S

end OAI.NumberTheory.Langlands.Panel.Session
