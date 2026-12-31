module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterDraft
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bidder
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost

/-!
# Bidding on drawer cuts; drawer property of ticket cuts

A bank-supported entry map pushes a root target to the actual
source price. If a solution is drawable there, one can bid paying
at most the shortage while issuing a coin reaching solution
and still lying in the actual source price.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

section

variable {B : Bench} {p : Lamp B} {r : B.S.Region} {X D T : B.N}

theorem bid_reach (a : Furnished p) (hr : B.S.Bank r)
    {U : p.Cut X} {V : p.Cut D} (h : p.Free U) (k : Drawer r V)
    {f : B.Arr X D} (hf : B.s.Supports r f)
    {P : p.Cut D} (e : (p.eye.map f).push U = P) :
    ∃ w : TokenBid X, w.Paid p U r ∧ w.loss p U = p.gap P V ∧
      (p.eye.map (w.coin ≫ₐ f)).range ≤ P ∧
      (p.eye.map (w.coin ≫ₐ f)).range ≤ V := by
  obtain ⟨w,q,g,l⟩ := bid a hr h inf_le_left
    ((drawer_of_free hr h).inf hr a.rich (k.pull hr a.rich hf))
  refine ⟨w,q,?_,?_⟩
  · rw [g, Lamp.gap_inf, ← Lamp.gap_gc, e]
  · rw [p.eye.map_seq, Mor.range_seq, ← e]
    exact ⟨Mor.push_mono _ (le_inf_iff.mp l).1, Mor.push_le_iff.mpr (le_inf_iff.mp l).2⟩

theorem Drawer.wr (a : p.Good)
    {U : p.Cut X} (h : Drawer r U) (E : B.N) :
    Drawer r (p.wr U E) := by
  obtain ⟨Y,f,b,rfl⟩ := h
  exact ⟨_,_,b.wr E,(a.bright.wr_range_map ..).symm⟩

theorem Drawer.passive {U : p.Cut X} (h : Drawer r U) (f : Mor X T) :
    Drawer r ((p.eval.map f).push U) := by
  rw [← p.eye.map_passive]
  exact h.push (B.s.supports_passive ..)

end

open Supply

variable {I : Type} {M : Machine I} {i : I} {p : Lamp (M.bench i)}
    {r : (M.bench i).S.Region}

theorem Slip.Supported.map {u : Slip M i} (h : u.Supported r) (Y : Tokens) :
    (M.bench i).s.Supports r (u.map Y) := by
  unfold Supported at h
  exact ((M.bench i).s.supports_passive ..).seq
    ((h.wl _).seq ((M.bench i).s.supports_passive ..))

namespace Chart

variable (P : Chart p) (r : (M.bench i).S.Region)

/-- Ticket cut at a word. -/
def signed (Y : Tokens) :=
  (p.eye.map ((ticket M i r Y).map Y)).push (rootRate P r Y)

def atom (t : Atom (M.N i) Grade) :=
  (p.eval.map (M.orient i t)).push (p.wr (P.signed r (word t)) t.aux)

/-- Ticket cut on wire. -/
def ticketCut (x : Pkt (M.N i) Grade) : p.Cut (M.wire i x) :=
  Finset.univ.sup fun j => (p.eval.map (M.into i x j)).push (P.atom r (x.term j))

theorem drawer (a : p.Good) (hr : (M.bench i).S.Bank r)
    {x} (h : CoverFees P r x) :
    Drawer r (P.ticketCut r x) := by
  refine Finset.sup_induction Drawer.bot (fun _ b _ c => b.sup c) ?_
  intro j _
  refine Drawer.passive (Drawer.passive (Drawer.wr a ?_ _) _) _
  exact (drawer_of_free hr (h j).1).push ((h j).2.map _)

end Chart

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
