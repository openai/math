module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spar
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RigWins
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StillJoin
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Rig tackle

A tackle delivers values to a raw skiff from an ordinary skiff,
using a link which is natural and becomes an isomorphism in each
state modulo negligible error. Apply the rig theorem to compare
values on raw skiffs through another link.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}
variable {s : Station I} {p : Lamps M} {P Q : Plate p}
variable {d : Tonnage I} {C : I → Tokens} {x y : Qty}
variable {a b c : RigSkiff M}

namespace Spar

def Clear (f : Spar a b) (s : Station I) (p : Lamps M) (d : Tonnage I) (C : I → Tokens) :=
  ∀ ⦃w Z⦄, SeaNow s C w Z → d.Zero s fun i => (p i).damage (f.arr i (Z i))

theorem Clear.comp {f : Spar a b} {g : Spar b c} (hf : f.Clear s p d C)
    (hg : g.Clear s p d C) (l : ∀ i, (p i).Full) :
    (f.comp g).Clear s p d C := by
  intro w Z h
  exact ((hf h).add (hg h)).down (fun i => (p i).damage_nonneg _)
    (Eventually.of_forall fun i => (l i).damage_seq ..)

def rig (f : Spar a c) (g : Spar b c) : TrimRig M where
  a := a
  b := b
  target i Z := c.hold i Z
  link i Z := ⟨f.arr i Z,g.arr i Z⟩

theorem ready {f : Spar a c} {g : Spar b c}
    (ha : a.Out s d C x) (hb : b.Out s d C y)
    (sp : RoleSpare s.U C) (nf : f.Natural s C) (ng : g.Natural s C)
    (clear : g.Clear s p d C) :
    (f.rig g).Ready s p d C x y where
  left := ha
  right := hb
  spare := sp
  slack h := (clear h).down (fun i => (p i).ν_nonneg _)
    (Eventually.of_forall fun i => (p i).coker_le_damage _)
  kernel h := (clear h).down (fun i => (p i).ν_nonneg _)
    (Eventually.of_forall fun i => (p i).ker_le_damage _)
  step h h' _ op := by
    filter_upwards [h.fresh,h'.fresh,nf,ng] with i d₁ d₂ e₁ e₂
    exact ⟨⟨c.hoisted i p op _ _, e₁.watch p _ d₁ d₂ op, e₂.watch p _ d₁ d₂ op⟩⟩

end Spar

structure Tackle (a : RigSkiff M) where
  base : RigSkiff M
  arm : Spar base a

namespace Tackle

def price (u : Tackle a) (P : Plate p) (i) : (p i).Cut (a.hold i ∅) :=
  (u.arm.watch p i ∅).push (u.base.value i P ∅)

structure Good (u : Tackle a) (s : Station I) (p : Lamps M) (d : Tonnage I)
    (C : I → Tokens) (x : Qty) : Prop where
  out : u.base.Out s d C x
  natural : u.arm.Natural s C
  clear : u.arm.Clear s p d C
  spare : RoleSpare s.U C

namespace Good

variable {u : Tackle a} {v : Tackle b} (hu : u.Good s p d C x) (hv : v.Good s p d C y)
variable (k : s.Adjusted) (l : ∀ i, (p i).Full) {f : Spar a b} (hf : f.Natural s C)
include hu hv k l hf

theorem sends (sq : Squeeze s x y P Q) :
    d.Zero s fun i => (p i).gap ((f.watch p i ∅).push (u.price P i)) (v.price Q i) := by
  simp only [price,← Mor.seq_push,← Spar.watch_comp]
  exact (Spar.ready hu.out hv.out hu.spare (hu.natural.comp hf)
    hv.natural hv.clear).wins k l sq

theorem fills (clear : f.Clear s p d C) (sq : Squeeze s y x Q P) :
    d.Zero s fun i => (p i).gap (v.price Q i) ((f.watch p i ∅).push (u.price P i)) := by
  simp only [price,← Mor.seq_push,← Spar.watch_comp]
  exact (Spar.ready hv.out hu.out hv.spare hv.natural (hu.natural.comp hf)
    (hu.clear.comp clear l)).wins k l sq

end Good
end Tackle

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
