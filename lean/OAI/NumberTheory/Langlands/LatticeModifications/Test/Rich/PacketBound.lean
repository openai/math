module

public import OAI.NumberTheory.Langlands.LatticeModifications.Operator
public import OAI.NumberTheory.Langlands.Price.MapBounded
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.ProbePeak
import OAI.NumberTheory.Langlands.Probe.Pencil.Concert

/-! Evaluation at any packet (including zero rank) is a bounded functor. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

open DG Lab _root_.CategoryTheory Limits Probe

variable {ι : Type} {S : Test ι}

variable [OperatorLaw] [PricingAPI] [PianoLaw]
  {C : DGCat.{0}} [Stable C]

theorem Rich.vertex_bounded {d} (r : S.Rich d) (P : Price C.triCat)
    (p : P.Complete) {z} (hz : z ∈ S.cone.tube) {h}
    (t : S.T.Obj) :
    ((S.venue P h).P.price z).MapBounded P (vert C t).h := by
  obtain ⟨_,_,g,_,α,w,s,rfl,a⟩ := r.operator hz
  refine a.generates (fun t => ((S.venue P h).P.price _).MapBounded P (vert C t).h)
    (Price.MapBounded.thick _ (fun X => X.h) (fun _ _ => rfl) (fun X => X.exact))
    (fun x => ?_) t
  have b := (s.display (h := h) r ⟨P,p⟩ a.mem hz).mapBounded.trans
    (Probe.Pencil.evaluation_bounded (model g ⟨P,p⟩).toView a.mem x)
  exact b.blend b fun X => .retract (Retract.refl _)

theorem Rich.atPacket_bounded {d} (r : S.Rich d) (P : Price C.triCat)
    (p : P.Complete) {z} (hz : z ∈ S.cone.tube) {h}
    (t : S.Packet) :
    ((S.venue P h).P.price z).MapBounded P (S.atPacket C t).h :=
  r.vertex_bounded P p hz _

end OAI.NumberTheory.Langlands.LatticeModifications.Test
