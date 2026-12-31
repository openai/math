module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Majesty
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Grip

/-! # Chest tickets on a pricing stage -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open PIT Supply Custodian Clerk Ministry
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
  {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
  [Serre.Available.{0}]
  {Q : Floor r h e}
  {paint : Worth.Paint S r} {x : Qty} {b : Batch M.N} {j : ℚ}
open LongBridge
open scoped Ac

abbrev row (Q : Floor r h e) (x : Qty) (b : Batch M.N) (d) (f) :=
  chest Q d f x b

abbrev par (Q : Floor r h e) (x : Qty) (b : Batch M.N) :=
  row Q x b false 0

abbrev seat (Q : Floor r h e) (x : Qty) (b : Batch M.N)
    (j : ℚ) (d) (f) (e) :=
  segment (par Q x b) (row Q x b d f) e Ω j

structure Theater (Q : Floor r h e) (paint : Worth.Paint S r)
    (x : Qty) (b : Batch M.N) (j : ℚ) where
  splendor : Splendor Q paint
  aud : Audience r x b
  D : Duty s.Pair (Worth.Mask S) (Batik Q x b)
  w : Pane.Law
  wages : Majesty Q paint x b j D w

lemma Splendor.theater (sp : Splendor Q paint)
    (v : Audience r x b) (br : Broad e r paint x j) : Nonempty (Theater Q paint x b j) := by
  obtain ⟨D,w,h⟩ := sp.wages v br
  exact ⟨sp,v,D,w,h⟩

namespace Theater
variable (t : Theater Q paint x b j)
  {f : e.P.O.Fee} {i : Tape M b b}

lemma grip : Grip (par Q x b) j (Worth.mass Ω) t.w t.D where
  live := t.splendor.aura.live t.aud _ (valid_zero t.splendor.basic)
  pos := t.wages.pos
  ok := t.wages.ok
  law := t.wages.lust.pair.toLaw
  bare := t.wages.bare

lemma capture (d) (hf : e.P.O.Valid f) :
    (row Q x b d f).captured (par Q x b) = t.D.pay (e.toll d f) :=
  (capture_self (t.splendor.aura.live t.aud d hf)).trans (t.wages.paid hf).2.symm

include t in
lemma ticket (d) (hf : e.P.O.Valid f) (hi : wireMap r.U L i = aid _) :
    Ticket (par Q x b) (row Q x b d f) i := by
  have l := t.grip.live
  have l' := t.splendor.aura.live t.aud d hf
  have e : (movie Q x b d f).M ≤ (par Q x b).prism.M := by
    rw [← (t.wages.paid hf).2, ← t.grip.bare.root]
    exact t.grip.law.anti (.const _) (t.wages.paid hf).1
      (toll_nn t.splendor.basic d hf)
  have top : (row Q x b d f).cabin.top ≤ (par Q x b).cabin.top :=
    Mor.push_mono _ ((dial Q).get_mono e)
  refine ⟨l',hi, fun z ↦ ?_⟩
  rw [hi,Mor.aid_push]
  cases z
  · rw [← l.stable.high, ← l'.stable.high]
    exact top
  · rw [← l.stable.low, ← l'.stable.low]
    exact Mor.push_mono _ top

end Theater

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
