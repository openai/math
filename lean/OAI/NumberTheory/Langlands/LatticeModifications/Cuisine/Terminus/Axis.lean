module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flavor

/-!
# Wage from one axis

We take two sets S,T of slots, Peel from S. In twin use,
each set is a singleton; we allow either order.

Origination local to one station:
* unary portions, e.g. XP positive coupon;
* peel from S gives credit;
* family through poses defines a paid wage.

The `Axis` specifies a unary portion for each fee. It is eligible on a
domain `pose` of joint (width, fee) pairs when through that domain
it always has unary flavor and sends between unary swarms across
poses (width increase, same fee).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}


open Stereo

def Adapted (t : Twin) (S T : Finset ℕ) :=
  S = {t.x} ∧ T = {t.y} ∨ S = {t.y} ∧ T = {t.x}

abbrev Duo (x : Lot K I) (S T : Finset ℕ) :=
  Tandem x.hedge.st x.v.lamp S T

abbrev edge (x : Lot K I) (S : Finset ℕ) :=
  x.hedge.st.onSlots S

/-- The unary Swarm predicate. Argument q is already restricted. -/
abbrev Solo (x : Lot K I) (S : Finset ℕ) (q : Qty) :=
  Swarm (M := x.M) (edge x S) q

abbrev Split (x : Lot K I) :=
  Peeler x.hedge.st x.v.lamp

structure Axis (x : Lot K I) where
  pay : ℚ → Portion x.U x.v.lamp

def Axis.credit (a : Axis x) (S : Finset ℕ) : Credit x.U x.v.lamp :=
  fun q b => (a.pay b).peel S q


def Axis.wage (a : Axis x) (S : Finset ℕ) (pose : Qty → ℚ → Prop)
    (r : Recipe x.U x.v.lamp Z) : Wage x.U x.v.lamp Z where
  recipe := r
  pose := pose
  credit := some (a.credit S)

structure Axis.Eligible (a : Axis x) (S : Finset ℕ) (pose : Qty → ℚ → Prop) : Prop where
  flavor {q b} : pose q b → ∃ c, Flavor (edge x S) (a.pay b) (q.onSlots S) c
  sends {q r b} : pose q b → pose r b → q ≤ r → ∀ {m n},
    Solo x S (q.onSlots S) m → Solo x S (r.onSlots S) n →
    ∀ f : Tape x.M m n,
      (mealMap x.U x.v.lamp f).push (a.pay b (q.onSlots S) m) ≤
        a.pay b (r.onSlots S) n

variable {S T : Finset ℕ} {t : Twin} {q r : Qty}
variable {m n : Batch x.M.N}

omit [Serre.Available] in
theorem Adapted.duo (h : Adapted t S T) (p : Fleet x t q m) :
    Duo x S T q m := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact p
  · exact p.symm

variable {a : Axis x} {pose : Qty → ℚ → Prop} {b : ℚ}

namespace Axis.Eligible

variable (h : a.Eligible S pose) (s : Split x S T)
include h s


theorem pushes (pq : pose q b) (pr : pose r b) (le : q ≤ r)
    (u : Duo x S T q m) (v : Duo x S T r n) (f : Tape x.M m n) :
    (mealMap x.U x.v.lamp f).push (a.credit S q b m) ≤ a.credit S r b n :=
  s.peelSends u v (h.sends pq pr le (s.swarm u) (s.swarm v)) f

theorem equal (p : pose q b) (u : Duo x S T q m) (v : Duo x S T q n)
    (f : Tape x.M m n) (iso : (mealMap x.U x.v.lamp f).IsIso) :
    (mealMap x.U x.v.lamp f).push (a.credit S q b m) = a.credit S q b n := by
  obtain ⟨_,l⟩ := h.flavor p
  exact s.peelIso u v (l.iso (s.swarm u) (s.swarm v)) f iso

theorem steady (hs : Adapted t S T) (p : pose q b) : Steady x t q (a.credit S q b) :=
  fun u v => h.equal s p (hs.duo u) (hs.duo v)

theorem circulates (hs : Adapted t S T)
    {wide : Qty → Prop} (w : ∀ q b, pose q b → wide q)
    (X : Geo x) (recipe : Recipe x.U x.v.lamp Z) :
    Circulates x t wide (a.wage S pose recipe) where
  wide := w _ _
  steady := h.steady s hs
  carries p u p' v le _ := h.pushes s p p' le (X.tandem u _ _) (X.tandem v _ _)

end Axis.Eligible

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
