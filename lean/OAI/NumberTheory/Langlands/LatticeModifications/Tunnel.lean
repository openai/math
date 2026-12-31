module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Tower

/-!
# Narrow via ternary tunnel

The dual argument to `NarrowCross` (`Glass/Fibre`). Use when the
prolongation is by monic legs. Gives the same `Via` for use with
`Tower`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass
open scoped Ac

variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D] {N J : Type}
  {g : Glass C D N J} {i j k t : J}

lemma Link.monic (c : g.Cogenerates) (l : g.Link i j) (p : g.Piece)
    (h : (l.edge p.X).Monic) : (l.map p).Monic := by
  obtain ⟨f,hf,a⟩ := c p.X p.q.lo
  apply (l.square p).monic
  rw [← (p.paints _).lo, ← (p.paints _).lo, ← a, ← a, ← Mor.ker_seq,
    ← l.comm f hf, Mor.ker_seq, h.ker, Mor.pull_bot]

structure Tunnel (τ : g.Clip) (l : g.Link i t) (m : g.Link j t) : Prop where
  ambient (X) : (l.edge X).range ≤ (m.edge X).range ⊔ (τ.atV t X).range
  monic (p : g.Piece) : (m.map p).Monic

namespace Tunnel

variable {τ : g.Clip} {p : g.Piece} (hg : g.Generates)
variable {l : g.Link i t} {m : g.Link j t} (h : Tunnel τ l m)
include hg h

lemma range_le (hp : τ.Narrow p) : (l.map p).range ≤ (m.map p).range := by
  rw [← Mor.push_top, ← Mor.push_top, (l.square p).push_le_iff,
    (m.square p).pull_push]

  rw [Sq.pull_top, Sq.pull_top]
  obtain ⟨f,hf,a⟩ := hg p.X p.q.hi
  have e s : (f s).range = (p.chart s).hi := (a s).trans (p.paints s).hi
  rw [← e, ← e, ← Mor.range_seq, ← Mor.range_seq,
    l.comm f hf, m.comm f hf, Mor.range_seq, Mor.range_seq]
  refine le_trans ((f t).push_mono (h.ambient _)) ?_
  rw [Mor.push_sup]
  refine sup_le_sup le_rfl ?_
  rw [← Mor.range_seq, ← τ.commute, Mor.range_seq, e]
  exact τ.narrow_at hp t

def lift (hp : τ.Narrow p) : Mor (p.out i) (p.out j) :=
  (h.monic p).lift _ (h.range_le hg hp)

lemma lift_seq (hp : τ.Narrow p) : h.lift hg hp ≫ₐ m.map p = l.map p :=
  (h.monic p).lift_seq ..

def thread : Thread τ i j where
  map := h.lift hg
  natural {p s} hp hs _ hf a ha := by
    apply (h.monic s).cancel.mp
    rw [Mor.seq_assoc, lift_seq, Mor.seq_assoc, m.natural hf a ha,
      ← Mor.seq_assoc, lift_seq, l.natural hf a ha]

lemma triangle {n : g.Link k t} (s : Tunnel τ m n) (e : g.Link i k)
    (hp : τ.Narrow p) (he : e.edge p.X ≫ₐ n.edge p.X = l.edge p.X) :
    (h.thread hg).map hp ≫ₐ (s.thread hg).map hp = e.map p := by
  change h.lift hg hp ≫ₐ s.lift hg hp = _
  apply (s.monic p).cancel.mp
  rw [Mor.seq_assoc, lift_seq, lift_seq]
  exact (e.map_seq p n l he).symm

end Tunnel
end OAI.NumberTheory.Langlands.LatticeModifications.Glass

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Book
open scoped Ac
variable {b : Bench} {H D : Heart} {e : b.Eye H} {d : Medium b.A}
variable {t : Scale H.C} {p : Book e d t D} {i j k a : p.Slot}

def Close (f : p.Arr i a) (r : p.Arr j a) :=
  ∀ X, (f X).range ≤ (r X).range ⊔ ((p.cut a).app _).range

theorem via_tunnel (g : p.glass.Generates) (c : p.glass.Cogenerates)
    {l : p.Arr i k} {f : p.Arr i a} {r : p.Arr j a} {s : p.Arr k a}
    (hl : Line l) (hf : Line f) (hr : Line r) (hs : Line s)
    (er : ∀ X, (r X).Monic) (es : ∀ X, (s X).Monic)
    (hfr : Close f r) (hrs : Close r s)
    (he : ∀ X, l X ≫ₐ s X = f X) : Via (thread l) j := by
  have u : Glass.Tunnel p.clip (link f) (link r) :=
    ⟨fun X => by rw [hf.edge g,hr.edge g]; exact hfr X,
      fun x => (link r).monic c x (by rw [hr.edge g]; exact er _)⟩
  have v : Glass.Tunnel p.clip (link r) (link s) :=
    ⟨fun X => by rw [hr.edge g,hs.edge g]; exact hrs X,
      fun x => (link s).monic c x (by rw [hs.edge g]; exact es _)⟩
  refine ⟨_,_,fun _ h => u.triangle g v (link l) (p.thin h) ?_⟩
  rw [hf.edge g,hl.edge g,hs.edge g,he]

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Book
