module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Sky

/-!
# Funding relations by bank inversion

Besides raw data (`Farm.Fund`), need a compatibility.
At a target grain with its fund:

* The object X in the proposed relation reads (at the corner)
  as some subobject of the total value, containing the fund cut;
  the latter is annihilated by q.
* Each legal shoot in can be realized. We even allow a
  relaxation of X for doing so (for use at positive fees).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight

open _root_.CategoryTheory PIT
open scoped Ac

namespace Farm

variable [Serre.Available.{0}]
variable {I : Type} {M : Machine I}
variable {ι : Type} {C D : TriCat.{0}} {E L : Ac.{0}} [Abel E] [Measured E] [Abel L] [Measured L]

variable (b : Farm M) (s : Sky ι D E) (F : C ⥤ D)
    (e : AF E L) (z : AF b.G L)

/-- Injection of the corner reading into the total value. -/
structure Ticket (X : C) (g : Grain M.N) where
  inc : Mor (e (s.val 0 (F.obj X))) (z (b.val (b.whole g)))
  monic : inc.Monic

variable {b s F e z} {X : C} {g : Grain M.N}

/-- Realizability after possible relaxation u. -/
def Ticket.Accepts (t : b.Ticket s F e z X g) : Prop :=
  ∀ a, b.Seed a b.c → ∀ f : b.hedge.Arrow a g, ∀ ε, 0 < ε →
    ∃ Y W, ∃ j : b.Ticket s F e z Y a, ∃ i : b.Ticket s F e z W g,
    ∃ v : Y ⟶ W, ∃ u : X ⟶ W,
      s.Bright (F.obj Y) ∧ s.Lit 0 (F.obj W) ∧
      (∀ x, 0 ≤ x → (s.map x (F.map u)).Monic) ∧
      e.map (s.map 0 (F.map u)) ≫ₐ i.inc = t.inc ∧
      e.map (s.map 0 (F.map v)) ≫ₐ i.inc = j.inc ≫ₐ z.map (b.map (b.carry f.shoot)) ∧
      len L (z (b.val (b.whole a))) ≤ len L (e (s.val 0 (F.obj Y))) + ε

variable (b s F e z)

/-- The compatibility assumption. -/
def Funds (k : ℝ) {T} (q : F.obj X ⟶ T) : Prop :=
  ∀ g, b.Seed g b.x →
    ∃ p : b.Fund k g, ∃ t : b.Ticket s F e z X g,
      z.sub p.cut ≤ t.inc.push (e.sub (s.map 0 q).ker) ∧ t.Accepts

end Farm

class FundAPI : Prop where
  relates [Serre.Available.{0}] {I : Type} {M : Machine I}
    {ι : Type} {C D : TriCat.{0}} {E L : Ac.{0}} [Abel E] [Measured E] [Abel L] [Measured L]
    {b : Farm M} {s : Sky ι D E} {F : C ⥤ D}
    (stable : b.Stable) (path : s.Path F)
    {e : AF E L} {z : AF b.G L} {r l} (he : e.Scales r) (hr : 0 < r) (hz : z.Scales l)
    {k X T} {q : F.obj X ⟶ T}
    (source : s.Lit 0 (F.obj X)) (target : s.Lit 0 T)
    (pay : b.Funds s F e z k q)
    {liability}
    (budget : len E (s.val 0 (F.obj X)) ≤ liability + l / r * (k * b.h)) :
    s.Relates F q liability

end OAI.NumberTheory.Langlands.LatticeModifications.Flight
