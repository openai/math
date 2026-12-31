module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Orbit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {n : ℕ} {J : I → Type} {i : I}
variable {e : Edict M D ι}
variable {l : Launch M D}


namespace Stationary

variable [Serre.Available.{0}] {d : D} (v : Stationary e o B)
include v

lemma anchorFees (w : Boats l e) (eff : e.head.eff d) :
    Fees e.st o e.head (l.band d) := by
  intro i j step
  obtain ⟨_,p,q,t⟩|⟨m,_,t⟩ := split_edge step
  · refine v.still_slow (sea w d i) (sea w d j) ?_ ?_
    · show (l.obj (Fin.tail i)).tag.width+0 ≤ (l.obj (Fin.tail j)).tag.width+0
      rw [t]
    · show e.head.eff (((l.obj (Fin.tail i)).tag.yaw + (if i 0 then -d else 0)) -
          ((l.obj (Fin.tail j)).tag.yaw + (if j 0 then -d else 0)))
      rw [t,add_sub_add_left_eq_sub,p,q]
      simpa
  · show Earn _ _ _ ((l.obj _).tilt (if i 0 then -d else 0))
        ((l.obj _).tilt (if j 0 then -d else 0)) _ (l.board.map m.le)
    rw [t]
    exact ((v.boat w).tilted _).fees v.toFirm _ _ m

lemma late (w : Boats l e) (eff : e.head.eff d) {z} (b : o.Washes e.st e.head d z l) :
    o.Late e d z l := by
  intro x a u lab _ live
  exact ⟨fun i j t p q =>
    v.paygo (sea w d i) (sea w d j) (v.anchorFees w eff i j t)
      x a (afloat u _) (afloat u _) (live i p) (live j q),
    fun _ => v.spin w b a u lab live⟩

end Stationary

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
