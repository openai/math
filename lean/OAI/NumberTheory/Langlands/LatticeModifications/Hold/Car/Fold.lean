module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Convoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Kite
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Car.CacheTransfer
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts

/-!
Raw folding to a single whole seed.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}
open Cache.Freight

variable {c : Rider x U m Y}

namespace Car
variable {r : Rig c} {p q : Car r}
variable {w u w' u' : Qty} {a b : ℝ}

variable {g h : c.V} {s t : Batch c.M.N}
abbrev pair (_r : Rig c) (s : Batch c.M.N) := c.t.batch.mul s

def drop (p : Car r) {g : c.V} (i : Tape c.M p.keel (s.mul g.box)) :
    Tape c.M p.deck (((pair r s).mul g.box).mul c.y.box) :=
  (shuffle r.side p.box c.t.batch p.v.box c.y.box).rewind.seq
    (((i.wl c.t.batch).seq (Rib.assoc _ _ _).rewind).wr c.y.box)

def foldTape (p : Car r) {g : c.V} (i : Tape c.M p.keel (s.mul g.box)) (t : Batch c.M.N) :
    Tape c.M p.deck (g.box.mul t) :=
  (p.drop i).seq (kite (pair r s) g.box c.y.box t)

variable {i : Tape c.M p.keel (s.mul g.box)} {j : Tape c.M q.keel (s.mul h.box)}
  (cold : Seam U (dart ((pair r s).mul c.y.box) t))

include cold in
lemma seam (si : Seam U i) : Seam U (p.foldTape i t) :=
  ((Seam.rewind _).seq (((si.wl _).seq (Seam.rewind _)).wr _)).seq (kite_seam cold)

variable {k : Tape c.M p.keel q.keel} {f : Tape c.M g.box h.box}
 (sq : (k.seq j).Same U (i.seq (f.wl s)))

include sq in
private lemma mid :
    ((k.wl c.t.batch).seq ((j.wl c.t.batch).seq (Rib.assoc _ _ _).rewind)).Same U
    (((i.wl c.t.batch).seq (Rib.assoc _ _ _).rewind).seq (f.wl (pair r s))) := by
  let A := c.t.batch
  have n := congrArg (fun z => (Rib.assoc A s _).rewind.seq (z.seq (Rib.assoc A s _).rewind))
     (Rib.band_assoc_right A s f)
  rw [Tape.assoc, Rib.rewind_band_seq, Tape.assoc, Rib.band_rewind, Tape.seq_id] at n
  rw [← Tape.assoc, ← Tape.wl_seq]
  refine ((sq.wl A).seq (.refl _)).trans ?_
  rw [Tape.wl_seq, Tape.assoc, n, Tape.assoc]

include sq in
private lemma dropping :
    ((p.topTape q k c.y.box).seq (q.drop j)).Same U
    ((p.drop i).seq ((f.wl (pair r s)).wr c.y.box)) := by
  unfold topTape jointUp drop
  rw [Tape.assoc, Tape.assoc, Rib.band_rewind_seq, Tape.assoc, ← Tape.wr_seq, ← Tape.wr_seq]
  exact (Tape.Same.refl _).seq ((mid sq).wr _)

include cold sq in
private lemma commute :
    ((p.topTape q k c.y.box).seq (q.foldTape j t)).Same U
    ((p.foldTape i t).seq (f.wr t)) := by
  unfold foldTape
  rw [← Tape.assoc]
  refine ((dropping sq).seq (.refl _)).trans ?_
  rw [Tape.assoc, Tape.assoc]
  exact (Tape.Same.refl _).seq (kite_nat cold f)

variable [Serre.Available.{0}]
include cold

lemma folded_iso (pfit : p.Fit w u a b)
    (ok : (plank U c.p).ok (glow c.p (g.box.mul t)))
    (si : Seam U i) :
    (mealMap U c.p (p.foldTape i t)).IsIso :=
  (seam cold si).iso (r.lot.total.fits pfit.deck_wave) ok

lemma folded_moves (pfit : p.Fit w u a b) (qfit : q.Fit w' u' a b)
    (ok : (plank U c.p).ok (glow c.p (g.box.mul t)))
    (si : Seam U i) (sj : Seam U j)
    (uses : f.Uses U c.hedge.region) (le : ∀ᶠ i in U.f, p.v.year i ≤ q.v.year i) :
    (p.gate.via (p.foldTape i t)).Moves (q.gate.via (q.foldTape j t)) (f.wr t) := by
  obtain ⟨k, ku, n⟩ := si.conjugate sj (uses.wl s)
  obtain ⟨v, m⟩ := moves pfit qfit (f := k) ⟨ku, le⟩
  have pay := meal_square (r.lot.total.fits qfit.deck_wave) ok (commute cold n)
  unfold Gate.via Gate.Moves
  dsimp only
  refine ⟨v, ?_⟩
  rw [← Mor.seq_assoc, m, Mor.seq_assoc, Mor.seq_assoc, pay]

end Car
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
