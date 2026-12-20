module

public import OAI.NumberTheory.ShaFiniteness.Cross.Comparison
public import OAI.NumberTheory.ShaFiniteness.Cross.Path
public import OAI.NumberTheory.ShaFiniteness.FS.SendMotion
import OAI.NumberTheory.ShaFiniteness.Flags.Action
import OAI.NumberTheory.ShaFiniteness.Tape.Read
import OAI.NumberTheory.ShaFiniteness.Activation.Route

/-!
# Symmetries from charge-preserving gates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function

variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : FS D} {p q : Nat.Primes} {R : S.Dose p} {k : Gate}

lemma FS.Dose.Fixed.gate_on_hist (h : R.Fixed k) :
    R.hist.On (S.tape.Stable (Op.gate k)) := by
  refine (S.on_charges ..).mpr fun v i => le_of_eq ?_
  have hx : S.motion k (cut (R.Q v) (R.g i.succ)) = cut (R.Q v) (R.g i.succ) := by
    rw [← cut_gateAct S.motion k (R.Q v), h v]
  exact congrArg (Subtype.val : S.states → _) hx

namespace Cross.Run
variable {s : S.menu} {d : ℝ} (r : Run R s q d)

def turn (h : R.Fixed k) (j : r.Time) : (r.B j).obj ⟶ₒ (r.B j).obj :=
  (S.send (Op.gate k) _ _).subMap _ _
    (S.tape.sol_act (Op.good_gate _) h.gate_on_hist (D.wc_gate k le_rfl))

theorem symmetry (h : R.Fixed k) :
    r.path.Symmetry ((S.slot s).vert (Op.gate k)) (S.send (Op.gate k) d d) (r.turn h) where
  inj_s := ((S.slot s).vert_gate_bijective k).1
  inj_p := (S.send_gate_bijective d k).1
  inj_b j _ _ e := (r.X j).incl_injective
    ((S.send_gate_bijective (r.time j) k).1 (congrArg (r.includeMap j) e))
  slot j := r.facts.gate (r.time j) h
  digit := S.send_gate_integral d k
  sections j := (S.send_gate_integral (r.time j) k).subMap _ _ _ _ _
  ev_comm j := Hom.ext fun x => DFunLike.congr_fun
    (S.ev_send s (Op.good_gate k) (D.wc_gate _ le_rfl)) (r.includeMap j x)
  digit_comm i := by
    have w := S.tape.digit_act q d (Op.good_gate k) (D.wc_gate _ (le_refl (r.time i.castSucc)))
    rw [S.tape.digAct_eq_send q d (Op.good_gate k) (by simp)] at w
    exact Hom.ext fun x => DFunLike.congr_fun w (r.includeMap i.castSucc x)

end Cross.Run
end OAI.NumberTheory.ShaFiniteness
