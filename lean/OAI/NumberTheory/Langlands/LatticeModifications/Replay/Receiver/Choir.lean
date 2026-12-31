module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Line
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Button
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Receiver.Broadcast
import OAI.NumberTheory.Langlands.AbelBipro

/-! # Sound of a request after realization -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]

namespace Receiver

variable (r : Receiver F D)

variable {A : Blend R} {g : Prism R (E.L.obj A.val)}
variable {W U V : (R.X 1).Act} {N : (R.X 0).Act}
variable {K L : Type} [Fintype K] [Fintype L]


abbrev view (g : Prism R (E.L.obj A.val)) :
    Frame (r.lhs A ⊗ₒ r.rhs) g.x.J :=
  g.frame.on r.G (r.seat A)

lemma anchor (a : Pitch E A U) :
    (r.view g).z ≫ₐ r.echo a.note = r.play (g.κ ≫ a.note.span) := by
  change (r.play g.κ ≫ₐ _) ≫ₐ _ = _
  rw [echo,Mor.seq_assoc,← Mor.seq_assoc (r.seat A).hom]
  rw [(r.seat A).hom_inv,Mor.aid_seq,r.play_comp]

set_option backward.isDefEq.respectTransparency.types false in
lemma view_sign (s : g.x.J → Bool) :
    (r.view g).sign s = r.play (g.x.p.sign s) := by
  rw [Frame.sign,Pack.sign,r.play_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (r.view g).e i = r.play (g.x.p.proj i ≫ g.x.p.incl i) from rfl]
  split
  · rw [← zero_sub,← zero_sub (g.x.p.proj i ≫ _),r.play_sub,r.play_zero]
    rfl
  · rfl

/-- Routes left or right to a note. -/
def pin {T : D} : Bool → Mor (bip T T) T := chord bip.fst bip.snd

/-- The cross test. -/
def crossTest (s : K → ↥g.code) (o : K → Bool) :
    Mor (bip (r.view g).Z (r.view g).Z) (r.view g).X :=
  ∑ i, pin (o i) ≫ₐ (r.view g).h ≫ₐ (r.view g).sign (s i).1

def crossSound (a : K → Pitch E A U) (o : K → Bool) (c : E.S.obj U ⟶ N) :
    Mor (bip (r.lhs A ⊗ₒ r.rhs) (r.lhs A ⊗ₒ r.rhs)) (r.hit N) :=
  ∑ i, pin (o i) ≫ₐ r.echo (a i).note ≫ₐ r.play c

lemma hear (a : K → Pitch E A U) (o : K → Bool) (c : E.S.obj U ⟶ N)
    {p ε} {M : Layout r.rhs}
    (h : Circuit.Heard M (r.tail (fun i => (a i).note) c) p ε) :
    Clicks M (fun _ x y => (len D).rk (bip.lift x y ≫ₐ r.crossSound a o c)) p ε := by
  refine Eq.mp (congrArg (fun f => Clicks M f p ε) ?_) (h.clicks o)
  funext W x y
  have e (b) : bip.lift x y ≫ₐ pin b = chord x y b := by cases b <;> simp [pin,chord]
  simp only [crossSound,tail,sound,Mor.sum_seq,Mor.seq_sum,← Mor.seq_assoc,e]

lemma solo (a : Pitch E A W) {p ε} {M : Layout r.rhs}
    (h : Circuit.Heard M (r.tail (fun _ : Unit => a.note) (𝟙 _)) p ε)
    (b : Bool) :
    Clicks M (fun _ x y => (len D).rk (chord x y b ≫ₐ r.echo a.note)) p ε := by
  refine Eq.mp (congrArg (fun f => Clicks M f p ε) ?_) (h.clicks (fun _ => b))
  funext W x y
  rw [tail,sound,Fintype.sum_unique,r.play_id,Mor.seq_aid]

end Receiver
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
