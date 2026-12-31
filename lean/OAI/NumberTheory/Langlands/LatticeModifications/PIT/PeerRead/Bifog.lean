module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.PeerRead.Redot
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.Bench
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Peer tests respect ordinary echoes

On every ordinary marker at a live word, `Agree`: two plates
have the same cuts through the fog calibrated by this marker.
With the flat fees of a narrow pitch, peer tests then transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.PeerRead

open Supply Cube Filter
open scoped Ac Topology

open Lamp.Shade in
private lemma amplify {B : Bench} {p : Lamp B} (hp : p.Good) {X} (U V : p.Cut X)
    {E : B.N} (h : B.rank E = 1) :
    p.ν ((p.wr U E).defect (p.wr V E)) = p.ν (U.defect V) := by
  have g := hp.bright
  have e (U) : loss (p.wr U E) (p.wr V E) = loss U V := by
    rw [loss_inf, ← g.wr_inf, g.len_wr, g.len_wr, loss_inf, h, mul_one, mul_one]
  rw [cost, cost, hp.wr, ← g.wr_push, e, e]

variable {I : Type} {M : Machine I} {p : Lamps M}

abbrev Agree (s : Station I) (x : Qty) (P Q : Plate p) :=
  OrdLE s x P Q ∧ OrdLE s x Q P

private abbrev hazeAt (s : Station I) (p : Lamps M) (m : I → Marker) : Fog I :=
  ⟨s.U, fun i => (p i).film, s.unit m, fun _ => Scale.unit_pos ..⟩

variable [Serre.Available.{0}] {s : Station I} (g : ∀ i, (p i).Good)
  {E : Battery M} {m : I → Marker}

private abbrev lens (s : Station I) (m : I → Marker) (E : Battery M) (A : I → Tokens)
    (P : Plate p) :=
  (hazeAt s p m).fuse.cut (fun i => P.wr i (A i) (E i))

include g

private lemma converts (r : RankOne M s.U E) {x A} (a : OrdMark s x A m)
    {P Q : Plate p} (h : Agree s x P Q) :
    lens s m E A P = lens s m E A Q := by
  have aux {P Q : Plate p} (d : OrdLE s x P Q) :
      lens s m E A P ≤ lens s m E A Q := by
    refine (Fog.cut_le ..).mpr ((d A m a).congr' ?_)
    filter_upwards [r] with i hr
    exact congrArg (· / s.unit m i) (amplify (g i) _ _ hr).symm
  exact le_antisymm (aux h.1) (aux h.2)

variable {D : Type} {n : ℕ}
    (adj : s.Adjusted) {fee : Entry I D} (flat : ∀ i, fee.year i = fee.width)
    {Y : Fin n → I → Tokens}
    (a : Schedule.SetUp s fee Y E) (q : Quiet s Y) {x : Qty}
include adj flat a q

lemma pay (j) {P Q P' Q' : Plate p}
    (w : s.F.White (x + fee.width)) (h : Agree s x P P') (k : Agree s (x+fee.width) Q Q')
    {f : StepOp (Y j) E}
    (t : Peer.Pay s x P Q f) : Peer.Pay s x P' Q' f := by
  obtain ⟨A,m,hA,op,fit,t⟩ := t
  refine ⟨A,m,hA,op,fit,?_⟩
  let B i := A i ∪ Y j i
  have hB := stepMark adj flat a q hA op.spare j fit w
  have conv (P Q) :
      ((hazeAt s p m).fuse.map fun i => f.spin p i (A i) (B i)).Sends
        (lens s m E A P) (lens s m E B Q) ↔
      Ble s p m (fun i => f.push P i (A i) (B i)) (fun i => Q.wr i (B i) (E i)) :=
    Fog.sends_cut ..
  apply (conv ..).mp
  rw [← converts g a.rank hA h, ← converts g a.rank hB k]
  exact (conv ..).mpr t

lemma test {P Q P' Q' : Vtx n → Plate p}
    (w : ∀ v : Vtx n, s.F.White (x + level v • fee.width))
    (h : ∀ v, Agree s (x + level v • fee.width) (P v) (P' v))
    (k : ∀ v, Agree s (x + level v • fee.width) (Q v) (Q' v))
    {f : ∀ j, StepOp (Y j) E}
    (t : Peer.Test s x P Q f) : Peer.Test s x P' Q' f := by
  intro l
  obtain ⟨A,m,hA,op,fit,t⟩ := t l
  refine ⟨A,m,hA,op,fit,?_⟩
  let B v i := A i ∪ fill Y v i
  have hB v := cubeMark adj flat a q hA op.spare fit v (w v)
  let V (P : Vtx n → Plate p) v := lens s m E (B v) (P v)
  have e : V P = V P' := funext fun v => converts g a.rank (hB v) (h v)
  have e' : V Q = V Q' := funext fun v => converts g a.rank (hB v) (k v)
  have conv (P Q) :
      LayerTest _ (fun s' t e => (hazeAt s p m).fuse.map
        fun i => spoke p f i (fun v => B v i) s' t e) (V P) (V Q) l ↔
      Small s p m (fun i => tooth f P Q i (fun v => B v i) l) :=
    Fog.gap_test ..
  apply (conv ..).mp
  rw [← e, ← e']
  exact (conv ..).mpr t

lemma one [AddCommGroup D] {ι : Type} {d d' : Duplex p D} {k : Heading D ι}
    (r : d.Rates s k) (e : d.zone = d'.zone)
    (ag : ∀ x b, d.zone x b → ∀ c, Agree s x (d.cut b c) (d'.cut b c))
    {f : ∀ j, StepOp (Y j) E}
    (t : Peer.One s d k fee.width fee.yaw f) : Peer.One s d' k fee.width fee.yaw f where
  raises := by
    rw [Duplex.Raises, ← e]
    exact t.raises
  pay hz j c := by
    rw [← e] at hz
    have h := t.raises _ _ hz
    exact pay g adj flat a q j (r.white h) (ag _ _ hz _) (ag _ _ h _) (t.pay hz j c)
  cube x b live :=
    test g adj flat a q (fun v => r.white (r.zone (live v)))
      (fun v => ag _ _ (r.zone (live v)) _) (fun v => ag _ _ (r.zone (live v)) _)
      (t.cube x b live)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.PeerRead
