module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Boost.Clever
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Reserve

/-!
# Stops at a premium
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Cuisine
variable {r : Cab M P}

namespace Boost

variable (m : Boost P) (J : UFrame ℕ) (b : Slate r)
    (sh : Shades r.lamp r.bare.lamp)

variable {m J b sh}
open Peak Rees

variable [Serre.Available.{0}]
    {e : Staff M} (w : Printshop r e) {g h : ℚ}
    (d : m.Daybreak J b sh (g*h))

/-- Fixed layout pays margin at any round. -/
def Aligned := ∀ j, (w j).duo.C = j.L.C

include d in
lemma Daybreak.halts (align : Aligned w)
    {a x u} (le : b.lease a x u) (z : Worth.Mask S) :
    ∀ᶠ i in J.f, ∀ o : m.RoundAt i z, o.L.Reserve g →
      Halt (w o.j).duo h (m.d i a) a ((o.yaw r e).ray a) x u := by
  have safe := d.cleared.runway le
  filter_upwards [d.opens le,
    d.neutral (safe.white_net d.good (!a)),
    (d.signals a (d.cleared.light le)).pos] with i active passive pos o layout
  refine ⟨sector_pair d.good.disjoint safe.white.supports,safe.nonneg,pos,?_⟩
  intro t room
  have n := active _ room
  rw [steppe_eq]
  refine ⟨?_,?_,?_⟩
  · cases a; exact Or.inr rfl; exact Or.inl rfl
  · rw [align]
    unfold Rees.Margin
    change (m.Q i false).ledger.live (_ -
      ((o.L.C+1)*h) • P.X.extend o.L.hx) _
    rw [layout.ext_x]
    cases a; exact n; exact passive
  · rw [align]
    unfold Rees.Margin
    change (m.Q i true).ledger.live (_ -
      ((o.L.C+1)*h) • P.Y.extend o.L.hy) _
    rw [layout.ext_y]
    cases a; exact passive; exact n
