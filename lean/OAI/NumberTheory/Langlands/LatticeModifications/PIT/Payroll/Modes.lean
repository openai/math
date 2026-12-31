module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Window

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {p q r : Sheet M.N D}
variable [Serre.Available.{0}] {k l : Bool} {f : MX M p.box q.box}


lemma Wage.same {g : MX M p.box q.box} (w : Wage s o h p q k f) (e : f.Same s.U g) :
    Wage s o h p q k g := by
  rw [Wage,← o.toViewer.airMap_same s e]
  exact w

lemma plus {g : MX M p.box q.box} (w : Wage s o h p q k f) (z : Wage s o h p q k g) :
    Wage s o h p q k (f+g) := by
  rw [Wage,o.toViewer.airMap_add]
  exact w.add z

lemma wage_direct (d : ∀ a, Zone o p (a+p.tag.yaw) →
    ∃ b, Zone o q (b+q.tag.yaw) ∧ h.relax b a ∧ ∀ c,
      (o.airMap s f).push (cap s o p (a+p.tag.yaw) c) ≤ cap s o q (b+q.tag.yaw) (c||k)) :
    Wage s o h p q k f :=
  Toll.direct d

omit [Serre.Available] in
lemma rise_white {x y} (w : s.F.White x) (z : s.F.supports y) (le : x ≤ y) : s.F.White y :=
  ⟨z,w.nonneg.trans le, fun _ h => let ⟨j,jp⟩ := w.positive _ h; ⟨j,jp.trans_le (le _)⟩⟩

namespace Firm
variable (v : Firm s o h B)
include v

lemma seq {g : MX M q.box r.box} (w : Wage s o h p q k f) (z : Wage s o h q r l g) :
    Wage s o h p r (k||l) (f.seq g) := by
  rw [Wage,o.toViewer.airMap_seq]
  apply w.seq z
  intro a b c t u
  rw [PIT.Heading.relax,← sub_add_sub_cancel a b c]
  exact v.valid.add t u

lemma softer (hq : Sound s q) (w : Wage s o h p q true f) :
    Wage s o h p q false f :=
  w.soft (fun _ => v.low hq)

lemma growth (hp : Sound s p) (hq : Sound s q)
    (le : p.tag.width ≤ q.tag.width) (speed : h.relax p.tag.yaw q.tag.yaw) :
    Wage s o h p q false f := by
  apply wage_direct
  intro a z
  have white := rise_white (v.w.rates.white z) (hq.choose_spec.approaches.supports) le
  obtain ⟨y,t⟩ := v.w.holds _ _ z _ white le
  refine ⟨a+p.tag.yaw-q.tag.yaw,?_⟩
  rw [sub_add_cancel]
  refine ⟨y, ?_, fun c => ?_⟩
  · rw [PIT.Heading.relax, sub_right_comm,add_sub_cancel_left]
    exact speed
  · rw [Bool.or_false]
    exact (v.sends_iff hp hq z y (f.tape o.mask) _ _).mp (t c (v.swarm hp z) (v.swarm hq y) _)

lemma constant (hp : Sound s p) (hq : Sound s q) (e : p.tag = q.tag) :
    Wage s o h p q false f :=
  v.growth hp hq (e ▸ le_rfl) (by rw [e,PIT.Heading.relax,sub_self]; exact v.valid.zero)

lemma smul (hq : Sound s q) (w : Wage s o h p q k f) (c : ℚ) :
    Wage s o h p q k (c • f) := by
  simpa only [Bool.or_false, MX.seq_smul,MX.seq_id] using
    v.seq (g := c • MX.id _ _) w (v.constant hq hq rfl)

omit [AddCommGroup D] v in
lemma honor_zero (eq : f.Same s.U 0) :
    (o.lease s).pass k p q f := by
  intro c
  rw [Tape.sends_iff_air,o.toViewer.tape_airMap,o.toViewer.airMap_same s eq,o.toViewer.airMap_zero]
  intro r t _ _
  rw [Mor.zero_push]
  exact bot_le

end Firm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
