module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.BinaryOperations

/-!
# Charge estimates: statements

For *Arithmetic estimates* B / *p-adic Schanuel* §7. Fixed parameters; then costs in the limit.
For the arrow case we state the conclusion even for arrows
on solutions of packed presentations; take no equations for
the ordered-generators application.

Signatures draw on TensorArrays.Literal;
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open Tensor Matrix Filter Topology

structure Quotation : Prop where
  cost (o : Wheel) {a b : PortLayout} {E m L} (h : Speckle o.fire a b E m L) (hl : 0 < L)
    {X : Type} [Fintype X] [Nonempty X] (R : Layout Plane X) (A : Matrix X b.port ℂ) :
    o.cost (R.prod a.bank) (vec (A * E)) ≤
      Real.exp (charge o.t a b m L) * o.cost (R.prod b.bank) (vec A)
  vol (o : Wheel) {X : Type} [Fintype X] [Nonempty X] (g h : Gen X)
    {E m L} (s : Speckle o.fire g.portLayout h.portLayout E m L)
    (hl : 0 < L) (eq : g.mat = h.mat * E) :
    o.vol g ≤ o.vol h + charge o.t g.portLayout h.portLayout m L
  retag (c : Clay) (s t : c.Ink) (f : ValuationType) :
    ∃ E, Speckle f s.portLayout t.portLayout E (c.number * c.number) 1 ∧
      (s.stack c.g).mat = (show Matrix (Sigma c.V) t.portLayout.port ℂ from (t.stack c.g).mat) * E
  panel (o : Wheel) (c : Clay) (s t : c.Ink) {X : Type} [Fintype X] [Nonempty X] (A ha) :
    |o.vol (c.panel (X := X) s A ha) - o.vol (c.panel t A ha)| ≤
      2 * fuel o.t s.portLayout t.portLayout (c.number * c.number)
  weight (o : Wheel) {X : Type} [Fintype X] (p : Tablet X) (s t : p.clay.Ink) :
    |p.weight o s - p.weight o t| ≤
      ((Fintype.card (p.K ⊕ X) : ℝ) + Fintype.card p.K) *
        (2 * fuel o.t s.portLayout t.portLayout (p.clay.number * p.clay.number))
  opening (o : Wheel) {X : Type} [Fintype X] [Nonempty X] (g h : Gen X)
    (s t : PairTag g.portLayout h.portLayout) :
    |o.vol (opening g h s) - o.vol (opening g h t)| ≤
      4 * (2 * max s.portLayout.rad t.portLayout.rad + o.t)
  fuel_small {ι : Type} (b : ChargeScale ι) {m n : ι → PortLayout} {k : ι → ℕ}
    (hm : Cap b.U (fun i => (m i).rad / b.eps i))
    (hn : Cap b.U (fun i => (n i).rad / b.eps i))
    (hk : b.Polyn k) :
    Tendsto (fun i => fuel (b.t i) (m i) (n i) (k i)) b.U (𝓝 0)
  hot : Hot
  arrow [Hot] {ι : Type} (C : PriceSystem ι) {d : Bulk ι} {X Y : Frame ι}
    (p : Scroll C.mood d X) (q : Scroll C.mood d Y) {M : Mats Y X} {s : ℝ}
    (h : ∀ r, s < r → ∃ k : ι → ℕ, C.Polyn k ∧ ∀ᶠ i in C.U, ∃ E,
      Speckle C.fire (p.pp i).portLayout (q.pp i).portLayout E (k i) (Real.exp (r / C.t i)) ∧
      (p.pp i).Action (q.pp i) (M i) E) :
    (p.lat C).Arrow (shift (q.lat C) s) M
  gen_le [Hot] {ι : Type} (C : PriceSystem ι) {d : Bulk ι} {X : Frame ι}
    (g h : BoundedGenerator C.mood d X)
    (s : ∀ r > 0, ∃ k : ι → ℕ, C.Polyn k ∧ ∀ᶠ i in C.U, ∃ E,
      Speckle C.fire (g.md i) (h.md i) E (k i) (Real.exp (r / C.t i)) ∧
      (g.gen i).mat = (h.gen i).mat * E) :
    g.scroll.lat C ≤ h.scroll.lat C

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
