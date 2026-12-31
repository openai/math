module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingOffice
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Monitor

/-!
# Office and full view

Ratio realizations: directly in amber, or (when depth=0, factor=1
and the ratio is in fact a full window) directly in glass.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Cube
open scoped Ac

variable {I D : Type} {M : Machine I} [Serre.Available.{0}]

namespace Office

variable (o : Office M D) (s : Station I)

@[instance_reducible]
def screen : Screen M D s.U (air s o.lamp).world where
  obj := o.airObj s
  map := o.airMap s
  cut := o.airRoom s
  zero := o.airMap_zero ..
  id := o.airMap_id ..
  add := o.airMap_add s
  seq := o.airMap_seq s
  same := o.airMap_same s

theorem gapFee_iff {n} (X : Board M D n) (k : ℕ) :
    o.gapFee s X k ↔ (o.screen s).clear X k := by
  have h := (haze s.U o.ink).gap_test (fun i v => o.obj (X.obj v).box i)
    (fun i _ _ e => o.map (X.map e.le) i) (fun i v => o.room (X.obj v) false i)
    (fun i v => o.room (X.obj v) true i) k
  rw [haze.cost_eq] at h
  exact h.symm

theorem stable {P} (h : ∀ {p}, P p → o.Rules s p) : (o.lease s).StableOn s.U P where
  zero x y := (h x).pass_zero (h y)
  id x := (h x).self
  add x y := (h x).pass_add (h y)
  seq x y z := (h x).pass_seq (h y) (h z)
  kill x y := (h x).pass_false (h y)
  same x y := (h x).pass_same (h y)

@[instance_reducible]
def monitor {P} (h : ∀ {p}, P p → o.Rules s p) :
    Monitor (o.screen s) (o.reader s.U) (o.lease s) P where
  stable := o.stable s h
  af := light ..
  exact := (light_sat ..).exact
  faithful := (light_sat ..).faithful
  sq x := (h x).good.sq
  hi x := (h x).good.sq_hi
  lo x := (h x).good.sq_lo
  square x y := (h x).square (h y)
  kill x y := ((h x).pass_true_iff (h y) _).mp

end Office

structure Viewer.ClearGlass (v : Viewer M) : Prop where
  clear : ∀ i X, (v.lamp i).film.Clear X
  fac : ∀ i, (v.lamp i).factor = 1

namespace Viewer

variable {v : Viewer M} (s : Station I)

def Bounded (v : Viewer M) (s : Station I) (a : Batch M.N) :=
  (air s v.lamp).Finite (v.airObj s a)

namespace ClearGlass
variable {p q : Sheet M.N D} (g : v.ClearGlass)

abbrev path := clearPath _ g.clear g.fac
abbrev af := g.path.beam s.U

include g in
theorem ok {a} (h : v.Bounded s a) :
    (tray s.U (fun i => (v.lamp i).H)).ok (v.obj a) :=
  (g.path.finite_obj_iff ..).mp h

def iso (p : Sheet M.N D) (hp : v.Bounded s p.box) :
    IsoA (v.airObj s p.box) (g.af s ((v.reader s.U).obj p)) :=
  (g.path.joint _ _ (g.ok s hp)).iso

theorem natural (hp : v.Bounded s p.box) (hq : v.Bounded s q.box) (f : MX M p.box q.box) :
    v.airMap s f ≫ₐ (g.iso s q hq).hom =
      (g.iso s p hp).hom ≫ₐ (g.af s).map ((v.reader s.U).map p q f) :=
  (g.path.joint_arrow _ _ _ (g.ok s hp) (g.ok s hq) (v.map f)).comm

def sq (p : Sheet M.N D) (hp : v.Bounded s p.box) :=
  Sq.epi _ (g.iso s p hp).hom_epic

theorem hi (p : Sheet M.N D) (hp : v.Bounded s p.box) :
    (g.sq s p hp).hi = ⊤ :=
  Sq.epi_hi _

theorem lo (p : Sheet M.N D) (hp : v.Bounded s p.box) :
    (g.sq s p hp).lo = ⊥ := by
  rw [sq, Sq.epi_lo]
  exact (g.iso s p hp).hom_monic.ker

theorem square (hp : v.Bounded s p.box) (hq : v.Bounded s q.box) (f : MX M p.box q.box) :
    (g.sq s p hp).Square (g.sq s q hq) (v.airMap s f)
      ((g.af s).map ((v.reader s.U).map p q f)) := by
  intro x y h
  rw [sq, Sq.epi_has] at h ⊢
  rw [← h, ← Mor.seq_apply, g.natural s hp hq, Mor.seq_apply]

end ClearGlass
end Viewer

namespace Office

variable (o : Office M D) (s : Station I)

structure FullWindow (p : Sheet M.N D) : Prop where
  hi : o.airRoom s p false = ⊤
  lo : o.airRoom s p true = ⊥

variable {o s} {p : Sheet M.N D}

private def windowIso (h : o.Rules s p) (f : o.FullWindow s p) :
    IsoA (o.airObj s p.box) (light s.U o.ink ((o.reader s.U).obj p)) := by
  refine (Sq.refl _).iso h.good.sq (.refl _) ?_ ?_
  · rw [h.good.sq_lo]
    change (aid _).push _ = o.airRoom s p true
    simp [f.lo]
  · rw [h.good.sq_hi]
    change (aid _).push _ = o.airRoom s p false
    simp [f.hi]

theorem Rules.bounded_glass (h : o.Rules s p) (f : o.FullWindow s p) :
    o.Bounded s p.box := by
  rw [Viewer.Bounded, Fog.Finite, (air s o.lamp).ν_iso (windowIso h f)]
  exact (amberPath _).finite_beam _ _

theorem Rules.len_glass (h : o.Rules s p) (g : o.ClearGlass) (f : o.FullWindow s p) :
    len _ ((o.toViewer.reader s.U).obj p) = len _ ((o.reader s.U).obj p) := by
  have e := (air s o.lamp).ν_iso
    ((g.iso s p (h.bounded_glass f)).symm.trans (windowIso h f))
  exact (ENNReal.ofReal_eq_ofReal_iff ((len _).nonneg _) ((len _).nonneg _)).mp
    ((g.path.ν_beam ..).symm.trans (e.trans (ν_light ..)))

variable (o s)

@[instance_reducible]
def glassMonitor (g : o.ClearGlass) {P}
    (h : ∀ {p}, P p → o.Rules s p) (f : ∀ {p}, P p → o.FullWindow s p) :
    Monitor (o.screen s) (o.toViewer.reader s.U) (o.lease s) P where
  stable := o.stable s h
  af := g.af s
  exact := g.path.beam_exact s.U
  faithful := g.path.beam_faithful s.U
  sq x := g.sq s _ ((h x).bounded_glass (f x))
  hi x := (g.hi ..).trans (f x).hi.symm
  lo x := (g.lo ..).trans (f x).lo.symm
  square _ _ _ := g.square s _ _ _
  kill x y := ((h x).pass_true_iff (h y) _).mp

end Office

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
