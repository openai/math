module
public import OAI.NumberTheory.ShaFiniteness.Initial.Rebind.Start

/-!
# Power twists in separation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits Stage Stage.Obj Tower WC WC.Bundle Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s t : Stamp}

namespace Board
variable (P : Board D W s)

open Classical in
def Twist (q : Nat.Primes) (x : ℝ) : P.Bases :=
  fun u => if u.1 = q then P.shift u x (P.enf u) else P.enf u

theorem twist_fin (q x) : ∀ᶠ u in cofinite, P.Twist q x u = P.enf u :=
  (D.eventually_fst_ne q).mono fun _ hu => ite_eq_right hu

abbrev twisted (q x w) :=
  (P.sep w).modify (P.Twist q x) (P.twist_fin q x)

variable {P}

theorem Inter.integral_twisted {Q : Board D W t} {f : P.obj ⟶ₒ Q.obj} {w}
    (hi : P.Inter Q f) (h : (P.sep w).Integral (Q.sep w) f) (q x) :
    (P.twisted q x w).Integral (Q.twisted q x w) f := by
  refine Integral.modify _ _ _ _ h (fun u => ?_)
  unfold Twist
  split
  · exact hi.sends_shift (w := w) (w' := w)
      (h.specialize u).sync (h.specialize u).sends x
  · exact (h.specialize u).sends

namespace Olden
variable (h : P.Olden)
include h

theorem twisted_spec (q x w w' u) :
    (P.sep w).Spec (P.twisted q x w') (P.vert (D.pow q x)) u
      (P.hot u (D.lift (D.pow q x))) := by
  refine ⟨P.sync (D.rat_lift (D.rat_pow ..)) w w' u, ?_⟩
  change Tower.Hom.Sends _ _ (P.Twist q x u)
  unfold Twist
  split
  · subst q
    exact P.sends_shift ..
  · exact h.enf_maps (D.rat_lift (D.rat_pow ..)) u (fun _ =>
      Op.integralAt_qpow_other _ _ _ _ (Ne.symm ‹_›))

theorem integral_twisted_iff (q x w w') :
    (P.sep w).Integral (P.twisted q x w') (P.vert (D.pow q x)) ↔
    (P.can w).Integral (P.tilt w' (D.fiber q) x) (P.vert (D.pow q x)) := by
  have e : ∀ᶠ u in cofinite, P.Twist q x u = P.tiltBases (D.fiber q) x u :=
    ((P.twist_fin q x).and (P.enf_fin.and (P.tiltBases_fin (D.fiber q) x))).mono
      (fun _ z => (z.1.trans z.2.1).trans z.2.2.symm)
  refine fee_modify_iff (A := P.can w) (B := P.tilt w' (D.fiber q) x) _ _ P.enf_fin e ?_
  intro u
  have g := h.twisted_spec q x w w' u
  refine .inr ⟨_,⟨g.sync,?_⟩,g.sends⟩
  change Tower.Hom.Sends _ _ (P.tiltBases (D.fiber q) x u)
  rw [tiltBases]
  split
  · obtain rfl := (D.mem_fiber _ _).mp ‹_›
    exact P.sends_shift ..
  · exact h.pow_other u (Ne.symm ((D.mem_fiber _ _).not.mp ‹_›)) x

end OAI.NumberTheory.ShaFiniteness.Board.Olden
