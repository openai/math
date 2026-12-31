module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Pad.PadPier

/-! Bearing a pulse -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


namespace Tube
variable {a : Tube l H M} {b : Tube l H N}
variable {g : Gate a b}

theorem Gate.Can.pegs {x v y w}
    {i : a.rate x ≅ b.rate y}
    {j : a.rate v ≅ b.rate w} (h : g.Can i)
    {f : Shoot M x v} {p : Shoot N y y} {q : Shoot N y w}
    (av : a.seed v) (bw : b.seed w)
    (af : a.ok f) (bp : b.ok p) (bq : b.ok q)
    (fi : IsIso (a.stroke f))
    (sq : Draw i j (a.stroke f) (b.stroke p) (b.stroke q)) :
    g.Can j := by
  obtain ⟨ax, by'⟩ := h.seeds
  have pi := sq.peg
  have qi := sq.iso_num fi
  refine h.move (.atom ax av f af (asIso (a.stroke f)) rfl)
    ((Raft.atom by' by' p bp (asIso (b.stroke p)) rfl).symm.trans (.atom by' bw q bq (asIso (b.stroke q)) rfl))
    _ ?_
  change a.stroke f ≫ j.hom = i.hom ≫ inv (b.stroke p) ≫ b.stroke q
  rw [← sq.2]
  simp

variable {d : Bool}
variable {p : Batch M.N} {v : Grain M.N}
variable {q : Batch N.N} {w : Grain N.N}

/-- Sound through the gate (pulse minus escrow). -/
def Gate.Bears (g : Gate a b) (j : a.pool d p v ≅ b.pool d q w) : Prop :=
  ∃ i, g.Can i ∧ Carry i j (a.feed d p v) (b.feed d q w)

namespace Gate.Bears
variable {j : a.pool d p v ≅ b.pool d q w}

/-- Cover coupon. -/
theorem coupon (ap : a.Pad d p v) (bq : b.Pad d q w)
    {x y} {i : a.rate x ≅ b.rate y}
    {f : Shoot M x (load p v)} {u : Shoot N y y} {h : Shoot N y (load q w)}
    (gate : g.Can i) (av : a.seed (load p v)) (bw : b.seed (load q w))
    (af : a.ok f) (bu : b.ok u) (bh : b.ok h)
    (fi : IsIso (a.stroke f))
    (sq : Draw i j (a.stroke f ≫ a.feed d p v) (b.stroke u) (b.stroke h ≫ b.feed d q w)) :
    g.Bears j := by
  let k := ap.iso ≪≫ j ≪≫ bq.iso.symm
  have c : Carry k j (a.feed d p v) (b.feed d q w) := Carry.left ap.iso bq.iso _
  have := bq.feed
  refine ⟨k, gate.pegs av bw af bu bh fi ⟨sq.peg, ?_⟩, c⟩
  rw [← cancel_mono (b.feed d q w), ← sq.2]
  simp only [Category.assoc, c.hom]

theorem back {p' v' q' w'} (h : g.Bears j)
    {r : a.rate (load p' v') ≅ a.rate (load p v)}
    {s : b.rate (load q' w') ≅ b.rate (load q w)}
    (ar : a.Raft r) (bs : b.Raft s)
    {r' s'} (c : Carry r r' (a.feed d p' v') (a.feed d p v))
    (c' : Carry s s' (b.feed d q' w') (b.feed d q w)) :
    g.Bears (r' ≪≫ j ≪≫ s'.symm) := by
  obtain ⟨i,k,e⟩ := h
  exact ⟨r ≪≫ i ≪≫ s.symm, k.move ar.symm bs.symm _ (by simp [Carry]), c.trans (e.trans c'.symm)⟩

/-- Pay. -/
def pulse (h : g.Bears j)
    {r : Recipe a.U a.lamps Z} {s : Recipe b.U b.lamps Z}
    {c c' : T → Qty}
    (k : Earn (a.collateral r c _) (b.collateral s c' _) j) :
    Pulse g (a.pier r d p v c) (b.pier s d q w c') where
  iso := h.choose
  joint := j
  entry := h.choose_spec.2
  can := h.choose_spec.1
  earns := k

