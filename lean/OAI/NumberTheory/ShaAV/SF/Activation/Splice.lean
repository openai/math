module

public import OAI.NumberTheory.ShaAV.SF.Activation.Transit
public import OAI.NumberTheory.ShaAV.SF.Activation.Compile

/- Modified from ShaFiniteness.Activation.Splice; see also credits in ShaFiniteness. -/

/-!
# Comparison by re-expansion

The two operator paths apply to Ω via the primer. We work entirely
on the charged bar and in the forward direction to compare their
starts: use the end of the first path to push to Ω, and use the
translation identity to see that the end of the other path can
substitute. The probe translation moves Ω and its pullbacks little.
Finally strip off the offsets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

variable (J : ArchKitV d.arena) (s : SwitchV d.arena c.M)
variable (m : FinEmb d.K d.arena.p)

local notation "iris" => Board.Eye.iris (c.day m)
local notation "see" => Board.Eye.see (c.day m)
local notation "R" => c.offset w N

structure Leg (T U : d.script.Bop) : Prop where
  start : c.Operator w T
  path (σ) : CloseV w J c.l s (T σ) (U σ)
  here (σ) : At (d.script.emb m σ) (U σ)

/-- Ends of two paths approximately intertwined. -/
def Splice (T X : d.script.Bop) : Prop :=
  ∃ V U G, c.Translation w m V ∧ c.Leg w J s m T U ∧
    c.Leg w J s m X G ∧ c.Transit w m V U G

variable {c w J s m} {T U X : d.script.Bop}

lemma Leg.turn (p : c.Leg w J s m T U) : (c.day m).Turn U :=
  (c.day m).eligible_turn (fun σ => (p.path σ).finalEligible) p.here

namespace Primer

variable {N} [PriceTheory] {Y Z : c.Flag} (h : c.Primer w J N Y Z)
include h
local notation "Ω" => c.load w N Z

lemma leg (p : c.Leg w J s m T U) :
    dist (warp (see U) (iris (cadd (c.printFlag N T Z) R))) (iris Ω) ≤ c.mist := by
  have bu := c.full.eligible_bijective (fun σ => (p.path σ).finalEligible)
  rw [← p.start.unwarp_load N, ← dist_unwarp (see U), unwarp_warp,
    ← (c.day m).iris_unwarp p.turn.valid bu p.turn.bijective]
  refine le_of_sq_le_sq ((c.day m).dist_sq .. |>.trans ?_) (by money)
  change u.P * _ ≤ _
  refine (mul_le_mul_of_nonneg_left
    (dist_sq_cap (h.cap_load.unwarp _) (h.cap_load.unwarp _)) u.P_pos.le).trans ?_
  rw [d1_eq_of_len_eq (by simp)]
  have k := h.path_load p.start.rat p.path
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left k (by norm_num)) (by money)) u.P_pos.le).trans ?_
  money

/-- Through translation: on the charged screen,
the start-of-path operators give nearby flags. -/
lemma splice (fine : u.P ^ (100*A) ≤ N) (sp : c.Splice w J s m T X) :
    dist (iris (c.printFlag N T Z)) (iris (c.printFlag N X Z)) ≤ 5 * c.mist := by
  obtain ⟨V,U,G,v,p,q,transit⟩ := sp
  have fa := p.start.fresh h.fresh_work
  have fb := q.start.fresh h.fresh_work
  let a := iris (cadd (c.printFlag N T Z) R)
  let b := iris (cadd (c.printFlag N X Z) R)
  have ca : InCap (-(2*C0) - r0) (2*C0) a := by
    apply c.iris_cap m
    rw [← p.start.unwarp_load N]
    exact h.cap_load.unwarp _
  have reach : dist (warp (see G) (warp (see V) a)) (iris Ω) ≤ 3 * c.mist := by
    refine (dist_triangle4 _ (warp (see V) (warp (see U) a)) (warp (see V) (iris Ω)) _).trans ?_
    rw [dist_warp (see V)]
    exact (add_le_add (add_le_add (transit.dist_bound v.turn p.turn q.turn ca)
      (h.leg p)) (v.motion fine h.fresh_work)).trans_eq (by ring)
  refine (c.iris_cancel w N m fa fb).ge.trans ?_
  refine (dist_triangle_left a b (warp (see V) a)).trans ?_
  have near : dist (warp (see V) a) b ≤ 3 * c.mist + c.mist := by
    rw [← dist_warp (see G)]
    exact (dist_triangle_right _ _ _).trans (add_le_add reach (h.leg q))
  exact (add_le_add (v.motion fine fa) near).trans_eq (by ring)

end Primer
end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
