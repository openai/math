module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Passage.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-! Switches for moments at a common marker, from tracks. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk
open PIT Supply Filter
open scoped Topology Ac

variable {I : Type} {M : Machine I} {L : Lamps M}
variable {r : PIT.Station I} {x : Qty}
variable {m : I → Marker} {c : ℝ}

variable [Serre.Available.{0}] [TowKit] [OpenWater]
variable {a b : Batch M.N} {y u v : I → Qty}

private lemma pass_track (abo : Aboard r L) (white : r.F.White x) {R}
    (t : Tow.Track r.U R (fun d w => Moment r d x w m c ∧ Abuts r.U y w) a u b v) :
    Passage r L x a b := by
  induction t with
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | step f h k le _ gl =>
    obtain ⟨n,z⟩ := TowKit.glide _ _ abo h.1 k.1 white (h.2.symm.trans k.2) le gl
    have s := h.1.swarm white
    have t := k.1.swarm white
    exact .step f ⟨_,s.forms abo.wealth⟩ ⟨_,t.forms abo.wealth⟩ n
      (fun _ g => abo.sail.tight g s t f) z

lemma Passage.moment (abo : Aboard r L) (white : r.F.White x)
    (h : Moment r a x u m c) (k : Moment r b x v m c) (g : Abuts r.U u v) :
    Passage r L x a b := by
  have bank : BankZone r.U (M := M) (fun _ => ⊤) := .of_forall fun i => (M.bench i).S.bank_top
  exact pass_track abo white ((TowKit.replenishes abo.toAdjusted).moment
    (.of_forall abo.wealth) bank h k g)

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
