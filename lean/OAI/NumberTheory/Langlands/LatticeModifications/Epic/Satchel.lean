module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment

/-!
# Window-adjusted accounts

Auction charges viewed through a common window.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Mirror

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)]
open Filter
open scoped Ac Topology

variable {U : UFrame I}


universe u

/-- Collect capsule and store data for multi-player comparisons. -/
structure Satchel (C : I → Ac.{0})
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
    [∀ i, LengthComplete (C i)] where
  sites : I → Type
  S : Type u
  c : Capsule C sites
  s : Store sites S

namespace Satchel

open CategoryTheory.Langlands

variable (X : Satchel C)

abbrev CashList := ∀ i, Finset (X.sites i)

abbrev Reserve := ∀ i, Sb (gen _ (X.c.bundle i))

def Valid (U : UFrame I) (l : X.CashList) : Prop :=
  ∃ n, ∃ M, 0 ≤ M ∧ ∀ᶠ i in U.f, (∀ x ∈ l i, x ∈ X.s.tier i n) ∧
    (l i).card * X.c.mass i ≤ M * X.c.unit i

def posn (i) (w : ℝ) (a : X.S → ℝ) (x : X.sites i) :=
  genTail w (X.s.width i * a (X.s.tag i x)) (X.c.cut i x)

def order (W : I → ℝ) (a : X.S → ℝ) (l : X.CashList) (i) :=
  (l i).sup (X.posn i (W i) a)

def rate (i : I) := X.s.width i * X.c.unit i

lemma rate_pos (i : I) : 0 < X.rate i := mul_pos (X.s.width_pos i) (X.c.unit_pos i)

def cost (W : I → ℝ) (a : X.S → ℝ) (l : X.CashList) (i) :=
  rk (X.order W a l i) / X.rate i

def net (W : I → ℝ) (a : X.S → ℝ) (l : X.CashList) (K : X.Reserve) (i) :=
  rk (X.order W a l i ⊓ genRed (W i) (K i)) / X.rate i

def Upper (U : UFrame I) (W : I → ℝ) (a : X.S → ℝ) (v : ℝ) : Prop :=
  ∀ l, X.Valid U l → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, X.cost W a l i ≤ v + ε

def Earns (U : UFrame I) (W : I → ℝ) (a : X.S → ℝ) (v r : ℝ) : Prop :=
  ∃ K : X.Reserve, Tendsto (fun i => rk (K i) / X.c.unit i) U.f (𝓝 r) ∧
    ∀ ε : ℝ, 0 < ε → ∃ l, X.Valid U l ∧ ∀ᶠ i in U.f, v - ε ≤ X.net W a l K i

def Room (U : UFrame I) (W : I → ℝ) (a : X.S → ℝ) : Prop :=
  ∀ᶠ i in U.f, ∀ x, X.s.width i * a (X.s.tag i x) ≤ W i

end Satchel
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
