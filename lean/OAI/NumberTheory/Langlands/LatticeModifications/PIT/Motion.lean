module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades.Rates
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Peer
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Matching motions on wide and narrow

For an agreed pair of rate systems, `WalksFee` iff `WalksFee`. Also
`RunsFee` iff `RunsFee` for a quiet motion in good geometry, if both
systems satisfy the peer principle. This avoids having to analyze here
the errors in reducing signed coupons (which use receipt maps).

We also record how signed coupons reduce on wires. Here we only claim
that the wide value pushes to the narrow value — not that the wide cut
contains the deep cut exactly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades

open Filter Supply Cube
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I}
variable {p q : Lamps M} {S : Shades p q} (H : S.Sound s)
include H

variable [ShadeTools] {n : ℕ}
variable {P Q : Vtx n → Plate p} {P' Q' : Vtx n → Plate q}
variable {Y : Fin n → I → Tokens} {E : Battery M}

lemma Sound.small_tooth_iff (a : ∀ v, S.Matches s (P v) (P' v))
    (b : ∀ v, S.Matches s (Q v) (Q' v)) (f : ∀ j, StepOp (Y j) E)
    (m) (B : I → Vtx n → Tokens) (k) :
    Small s p m (fun i => tooth f P Q i (B i) k) ↔
      Small s q m (fun i => tooth f P' Q' i (B i) k) := by
  apply tendsto_congr'
  filter_upwards [eventually_all.2 a, eventually_all.2 b,H] with i ai bi hi
  congr 1
  refine hi.ν_gap _ _ _ ?_ (fun v => (ai v _).wr hi _) (fun v => (bi v _).wr hi _) k
  intro s t e
  exact hi.natural ((M.bench i).F.map ((f e.step.choose).act i ..))

lemma Sound.ordKS_iff (a : ∀ v, S.Matches s (P v) (P' v))
    (b : ∀ v, S.Matches s (Q v) (Q' v)) (x) (f : ∀ j, StepOp (Y j) E) :
    OrdKS s x P Q f ↔ OrdKS s x P' Q' f :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => H.small_tooth_iff a b f ..

lemma Sound.peer_test_iff (a : ∀ v, S.Matches s (P v) (P' v))
    (b : ∀ v, S.Matches s (Q v) (Q' v)) (x) (f : ∀ j, StepOp (Y j) E) :
    Peer.Test s x P Q f ↔ Peer.Test s x P' Q' f :=
  forall_congr' fun _ =>
    exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        H.small_tooth_iff a b f ..

lemma Sound.peer_pay_iff {P Q P' Q'} (a : S.Matches s P P')
    (b : S.Matches s Q Q') (x) {Y} (f : StepOp Y E) :
    Peer.Pay s x P Q f ↔ Peer.Pay s x P' Q' f :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      H.payTest_iff a b f ..

omit H

variable {D ι : Type} [AddCommGroup D] {d : Duplex p D} {e : Duplex q D}

theorem Agrees.walks_iff (h : S.Agrees s d e) (k : Heading D ι)
    (w b) (f : ∀ j, StepOp (Y j) E) :
    WalksFee s d k w b f ↔ WalksFee s e k w b f := by
  constructor <;> intro hw
  · refine ⟨hw.plain,(h.raises_iff ..).mp hw.raises, fun {_ _} hz j c => ?_,
      fun x a live => ?_⟩
    · rw [← h.zone] at hz
      exact (h.sound.ordPay_iff (h.cuts ..) (h.cuts ..) ..).mp (hw.pay hz j c)
    · exact (h.sound.ordKS_iff (fun _ => h.cuts ..) (fun _ => h.cuts ..)
        ..).mp (hw.cube x a live)
  · refine ⟨hw.plain,(h.raises_iff ..).mpr hw.raises, fun {_ _} hz j c => ?_,
      fun x a live => ?_⟩
    · rw [h.zone] at hz
      exact (h.sound.ordPay_iff (h.cuts ..) (h.cuts ..) ..).mpr (hw.pay hz j c)
    · exact (h.sound.ordKS_iff (fun _ => h.cuts ..) (fun _ => h.cuts ..)
        ..).mpr (hw.cube x a live)

theorem Agrees.one_iff (h : S.Agrees s d e) (k : Heading D ι)
    (w b) (f : ∀ j, StepOp (Y j) E) :
    Peer.One s d k w b f ↔ Peer.One s e k w b f := by
  constructor <;> intro hw
  · refine ⟨(h.raises_iff ..).mp hw.raises, fun {_ _} hz j c => ?_,
      fun x a live => ?_⟩
    · rw [← h.zone] at hz
      exact (h.sound.peer_pay_iff (h.cuts ..) (h.cuts ..) ..).mp (hw.pay hz j c)
    · exact (h.sound.peer_test_iff (fun _ => h.cuts ..) (fun _ => h.cuts ..)
        ..).mp (hw.cube x a live)
  · refine ⟨(h.raises_iff ..).mpr hw.raises, fun {_ _} hz j c => ?_,
      fun x a live => ?_⟩
    · rw [h.zone] at hz
      exact (h.sound.peer_pay_iff (h.cuts ..) (h.cuts ..) ..).mpr (hw.pay hz j c)
    · exact (h.sound.peer_test_iff (fun _ => h.cuts ..) (fun _ => h.cuts ..)
        ..).mpr (hw.cube x a live)

theorem Agrees.runs_iff (h : S.Agrees s d e) {k : Heading D ι}
    (hd : d.Peer s k) (he : e.Peer s k)
    {fee : Entry I D} (f : ∀ j, StepOp (Y j) E)
    (setup : Schedule.SetUp s fee Y E) (quiet : Quiet s Y) :
    RunsFee s s.Open d k fee.width fee.yaw (fun j => Op.ofStep (f j)) ↔
      RunsFee s s.Open e k fee.width fee.yaw (fun j => Op.ofStep (f j)) := by
  rw [hd.runs f setup quiet, he.runs f setup quiet]
  exact h.one_iff ..

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Lamp.Shade

variable {B : Bench} {p q : Lamp B} {S : Shade p q} {X : B.N}

lemma Reduces.finSup (H : S.Sound)
    {α : Type} (D : Finset α) (U : α → p.Cut X) (u : α → q.Cut X)
    (h : ∀ a, S.Reduces (U a) (u a)) : S.Reduces (D.sup U) (D.sup u) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Reduces, Mor.push_bot, AF.sub_bot]
  | insert a D _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact (h a).sup H ih

end Lamp.Shade

open Supply

namespace Shades

variable {I : Type} {M : Machine I} {s : Station I} [ShadeTools]
variable {p q : Lamps M} {S : Shades p q}
variable {P : Plate p} {Q : Plate q}

lemma Matches.claim (H : S.Sound s) (matchPQ : S.Matches s P Q)
    {b} (r : Receipts M b) :
    ∀ᶠ i in s.U.f, (S i).Reduces (P.claim r i) (Q.claim r i) := by
  filter_upwards [H, matchPQ] with i h a
  refine Lamp.Shade.Reduces.finSup h _ _ _ (fun _ => ?_)
  apply Lamp.Shade.Reduces.push_p h
  apply Lamp.Shade.Reduces.push_p h
  apply Lamp.Shade.Reduces.wr h
  exact ((a _).reduces h).push h _

end Shades
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
