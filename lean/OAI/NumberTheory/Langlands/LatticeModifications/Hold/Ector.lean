module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Rider

/-!
# Paying a corner

Realize positive grains literally or approximately.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory

open Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}

variable [Serre.Available.{0}]
variable {ι : Type} {C D : TriCat.{0}} {E L : Ac.{0}}
variable [Abel E] [Measured E] [Abel L] [Measured L]
variable (c : Rider x U m Y) (r : Sun C D ι E L) (z : AF c.G L)

/-- Actual-source insertion into a grain observation. -/
structure Bib (v : c.V) where
  obj : C
  inc : Mor (r.read obj) (z (c.val v))
  monic : inc.Monic

/-- Realization along positive seats. The same bibs work together,
including at the chosen target width. -/
structure Lens (P : c.V → Prop) where
  bib {w} : P w → Bib c r z w
  bright {w} (p : P w) : r.s.Bright (r.F.obj (bib p).obj)
  ride {v w} (p : P v) (q : P w) (f : c.hedge.Arrow v w) :
    ∃ a : (bib p).obj ⟶ (bib q).obj,
      r.map a ≫ₐ (bib q).inc = (bib p).inc ≫ₐ z.map (c.map f.shoot) ∧
      (c.Vacuum f.shoot → IsIso a)

variable {c r z} {v : c.V}

def Bib.Enters {A : C} (i : Mor (r.read A) (z (c.val v))) (b : Bib c r z v) : Prop :=
  ∃ a : A ⟶ b.obj,
    (∀ u, 0 ≤ u → (r.s.map u (r.F.map a)).Monic) ∧
    r.map a ≫ₐ b.inc = i

def Bib.Fills (b : Bib c r z v) (ε : ℝ) : Prop :=
  len L (z (c.val v)) ≤ len L (r.read b.obj) + ε

variable (c r z)

def Band (a b : Qty) (v : c.V) : Prop :=
  c.Here v ∧ (c.width v = a ∨ c.width v = b)

structure Ector {A : C} (i : Mor (r.read A) (z (c.val v))) : Prop where
  monic : i.Monic
  nearly (p : c.Here v) {w} (q : c.Here w) (ε : ℝ) :
    0 < ε →
    ∃ t : Lens c r z (Band c (c.width v) (c.width w)),
      (t.bib (w := v) ⟨p, .inl rfl⟩).Enters i ∧
      (t.bib (w := w) ⟨q, .inr rfl⟩).Fills ε

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
