module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Ticket
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.EchoCharge

/-! Fee for drum cabins. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
namespace Drum

variable {R : Arith} {K : GField} {S : Static}
  (d : Drum R K)

/-- The cabin uses the drum as a positive-rank row. -/
abbrev row : Row R.B := d.bundle.row (by rw [d.slots.rank, one_mul]; exact d.pos)

variable [Ambient R] {M : Mount S R}
  [LMS.CompletionTheory.{0}] {v : R.Place}
  (l : Halo v) {H : Alphabet} (q : v.system (M.r.row H))

def bell : d.Fee M H :=
  fun p => l.fee M.r d.row (route M.r p q)

theorem bell_pad (h : M.Valid) {A B : Alphabet}
    (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port H A) (f : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x : K.G → S.Flag A) :
    d.bell l q (p.trans f) (d.link h (fun g => S.run f (x g))) =
      d.bell l q p (d.link h x) := by
  rw [d.link_port, bell, route_trans]
  exact l.fee_route M.r d.row _ _ _

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
