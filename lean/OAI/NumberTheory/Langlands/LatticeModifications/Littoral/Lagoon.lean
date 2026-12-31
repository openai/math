module

public import OAI.NumberTheory.Langlands.LatticeModifications.Littoral.Freshwater
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DraftWager
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-!
# Lagoon: issuing a reversal fee in one year

No restriction on lift columns but support. The bid paid through a
root ticket, the trim coins selected to make the change *zero* at
viewer. Its loss is bounded by the shortage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Littoral

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Challenge

variable {t : Term I Idle}
variable (v : Viewer M) (c : Challenge M t) (r : Region M)

/-- Tests for reversal fee at current prefix. -/
structure Shore (i : I) (X : Tokens) : Prop where
  bank : (M.bench i).S.Bank (r i)
  furnished : Furnished (v.lamp i)
  apart : Disjoint X (t.text i)
  ticket : (PIT.ticket M i (r i) (X ∪ t.text i)).Supported (r i)
  aim (k) : (M.bench i).s.Supports (r i) (c.thrust X (v.mask i) k)
  via (k j) : (M.bench i).s.Supports (r i) (c.steer X (v.mask i) k j)

abbrev plank (M : Machine I) (X : Tokens) : Sheet M.N Idle :=
  ⟨Batch.text M (fun _ => X), 0⟩

variable {v c r} {i : I} {X : Tokens}

structure Surf (h : Shore v c r i X) (q : c.Draft i (r i) X) : Prop where
  paid : q.bid.Paid (v.lamp i) ⊤ (r i)
  loss : q.bid.loss (v.lamp i) ⊤ ≤ shortage v c (plank M X) i
  residual (k) : (v.lamp i).eye.map
    (q.signal h.apart ≫ₐ c.thrust X (v.mask i) k -
      ∑ j, q.column j ≫ₐ c.steer X (v.mask i) k j) = 0

theorem surfing (h : Shore v c r i X) :
    ∃ q : c.Draft i (r i) X, q.Covered ∧ Surf h q := by
  have hb : Subsingleton (board M t i X).idx := inferInstanceAs (Subsingleton (Unit × Unit))
  have hi := h.ticket.map (X ∪ t.text i)
  let p := v.lamp i
  let f := gang (r i) X t h.apart
  have hg : (M.bench i).s.Supports (r i) f :=
    hi.seq ((M.bench i).s.supports_passive ..)
  have k : Desk.Ready (r i) p (c.thrust X (v.mask i)) (c.steer X (v.mask i))
      (fun _ => ⊤) (fun _ => ⊥) := ⟨fun _ => .top,fun _ => .bot,h.aim,h.via⟩
  have hd := k.drawer h.bank h.furnished.rich
  obtain ⟨w,paid,loss,_,z⟩ := bid_reach h.furnished h.bank free_top hd hg rfl
  let g := (M.bench i).F.map (M.germ i).inv ≫ₐ w.coin ≫ₐ f
  have small : (p.eye.map g).range ≤ (p.eye.map (w.coin ≫ₐ f)).range := by
    unfold g
    rw [p.eye.map_seq]
    exact Mor.range_seq_le ..
  have hw := paid.2.2.2
  obtain ⟨m,hf,_,rem⟩ := k.solve h.bank h.furnished.rich
    (((M.bench i).s.supports_passive ..).seq (hw.seq hg)) (small.trans z)
  choose n hn e using fun j => M.write_col i (m j) (hf j)
  let q : c.Draft i (r i) X := ⟨w,n⟩
  have he : q.column = m := funext e
  refine ⟨q,⟨hw.seq hi,hn⟩,paid,loss.le.trans ?_,fun j => ?_⟩
  · unfold Desk.cut
    rw [Sb.prodPi_top,Sb.prodPi_bot,Mor.push_top,sup_bot_eq,Mor.push_top]
    exact p.gap_mono le_top _
  · rw [he]
    apply Mor.ext
    intro x
    rw [Mor.zero_apply]
    exact Sb.mem_bot.mp (rem j (Mor.mem_range.mpr ⟨x,rfl⟩))

theorem choose_cast (v : Viewer M) (c : Challenge M t) (r : Region M)
    (i : I) (X : Tokens) :
    ∃ q : c.Draft i (r i) X, q.Covered ∧ ∀ h : Shore v c r i X, Surf h q := by
  by_cases h : Shore v c r i X
  · obtain ⟨q,a,b⟩ := surfing h
    exact ⟨q,a,fun _ => b⟩
  · obtain ⟨q,a⟩ := Draft.covered_exists (c := c) (r := r i) (X := X)
    exact ⟨q,a,fun d => (h d).elim⟩

/-- Determined year-locally from prefix. -/
def chop (v : Viewer M) (c : Challenge M t) (r : Region M) (Y : I → Tokens) :
    c.Offer r Y where
  draft i _ := (choose_cast v c r i (Y i)).choose

theorem chopBacked (v : Viewer M) (c : Challenge M t) (r : Region M) (Y : I → Tokens) :
    (chop v c r Y).Backed where
  pulse i _ := (choose_cast v c r i (Y i)).choose_spec.1.backs
  lift j i _ := (choose_cast v c r i (Y i)).choose_spec.1.carries j

theorem chopSurf (Y : I → Tokens) (h : Shore v c r i (Y i)) (m) :
    Surf h ((chop v c r Y).draft i m) :=
  (choose_cast v c r i (Y i)).choose_spec.2 h

theorem chopChange (Y : I → Tokens) (h : Shore v c r i (Y i)) (k) :
    v.map ((chop v c r Y).change k) i = 0 := by
  simp only [Viewer.map, MX.glow, Offer.change, MX.fire_sub, MX.fire_sum, MX.fire_seq,
    Offer.pair_signal (chop v c r Y) h.apart]
  exact (chopSurf Y h (v.mask i)).residual k

end OAI.NumberTheory.Langlands.LatticeModifications.Littoral
