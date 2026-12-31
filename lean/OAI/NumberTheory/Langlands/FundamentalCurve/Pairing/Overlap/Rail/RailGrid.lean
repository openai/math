module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rail.TurnPrice

/-! # The grid of a dyad -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open ArithmeticIntersections Arith
open scoped Ac
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} {R : Arith}

namespace Rail
variable (r : Rail W R) {X Y : W.C}
variable [W.Laws]

def grid (a : Dyad X) : (r.meter X).Grid where
  A := r.base X
  C n := r.turn (a.s n) (r.base _)
  u n := r.turn (a.t n)
  step n x := by rw [a.t_succ,r.turn_trans]
  sup n := r.turn_sup _
  inf n := r.turn_inf _
  degree n := r.turn_degree _
  gain_C n := by
    rw [← turn_trans]
    change (r.meter X).gain _ (r.turn (a.u n) _) = _
    rw [a.u',turn_trans,turn_gain]

lemma grid_D (a : Dyad X) (n) :
    (r.grid a).D n = r.turn (a.u n) (r.base _) :=
  (r.turn_trans ..).symm

lemma grid_sharp (a : Dyad X) : (r.grid a).Sharp ↔ a.Sharp := by
  have eq (n) :
      (r.meter X).gap (r.grid a).A ((r.grid a).B n) ((r.grid a).C n) =
      slip (twice a.x n) (twice a.y n) :=
    r.turn_gap _ _ (a.swap n)
  unfold Meter.Grid.Sharp Dyad.Sharp
  simp only [eq]

end Rail
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
