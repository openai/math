module

public import OAI.NumberTheory.Langlands.PacketArray
import OAI.NumberTheory.Langlands.PP.CutsBasic

@[expose] public section

namespace OAI.NumberTheory.Langlands.PP

open ArithmeticIntersections.Packet

variable (S : PP Mat) {a b : Mat}

theorem cols_mono (b) : Monotone (S.cols (a := a) b) :=
  fun _ _ h => Finset.inf_mono_fun fun _ _ => S.pre_mono _ h

theorem rows_mono (a) : Monotone (S.rows (b := b) a) :=
  fun _ _ h => Finset.inf_mono_fun fun _ _ => S.pre_mono _ h

theorem rect_mono {p p' : S.pred a} {q q' : S.pred b}
    (hp : p ≤ p') (hq : q ≤ q') :
    S.rect p q ≤ S.rect p' q' :=
  inf_le_inf (S.cols_mono _ hp) (S.rows_mono _ hq)

theorem corect_mono {p p' : S.pred a} {q q' : S.pred b}
    (hp : p ≤ p') (hq : q ≤ q') :
    S.corect p q ≤ S.corect p' q' :=
  sup_le_sup (S.cols_mono _ hp) (S.rows_mono _ hq)

end OAI.NumberTheory.Langlands.PP
