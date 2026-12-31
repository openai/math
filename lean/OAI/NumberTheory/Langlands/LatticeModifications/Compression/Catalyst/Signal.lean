module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Data
public import OAI.NumberTheory.Langlands.EN.EntropyGeo

/-!
# Catalysts and signals

In `comp:row`, with `q` mapping a grid onto a finite group representing
the catalyst, the signal state on that group reads:

* residue modulo J, hot,
* after a choice of section, the digit state,
* remaining coordinates, cold.

Here defined with an arbitrary ambient subgroup in place of a grid. In fact
it only needs `q` on J.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

/-- A proposed catalyst quotient (`q` only used on a specified subgroup). -/
structure Catalyst (ι B : Type) where
  C : ALab finiteKit
  q : G ι B → C

variable {ι B : Type} [AddCommGroup B] {D : ALab finiteKit}

namespace Catalyst

/-- A quotient of K. -/
structure Valid (a : Catalyst ι B) (K : ML ι B) : Prop where
  add : ∀ x ∈ K, ∀ y ∈ K, a.q (x + y) = a.q x + a.q y
  surj : ∀ c, ∃ x ∈ K, a.q x = c

/-- Adequate precision for the signal. -/
structure Covers (a : Catalyst ι B) (K : ML ι B) (J : Mark ι B D) : Prop
    extends a.Valid K where
  le : J.J ≤ K
  ker : ∀ x ∈ K, a.q x = 0 → x ∈ J.J0


/-- Permissible coordinates on the catalyst label. -/
structure IsChart (a : Catalyst ι B) (J : Mark ι B D)
    {R P : Lab finiteKit} (e : Lab.Gate a.C.lab (R.prod (D.lab.prod P))) : Prop where
  residue : ∀ c c', (e c).1 = (e c').1 ↔ ∃ j ∈ J.J, c = c' + a.q j
  digit : ∀ c (j : J.J), (e (c + a.q j)).2.1 = (e c).2.1 + J.digit j

variable {H : Geo finiteKit}

/-- Signal at duration T. Specified if catalyst covers and digit state
has caps [0,T]. -/
def signal (a : Catalyst ι B) (J : Mark ι B D) (T : ℝ)
    (x : State H D.lab) : State H a.C.lab :=
  Classical.epsilon fun y => ∀ (R P : Lab finiteKit)
    (e : Lab.Gate a.C.lab (R.prod (D.lab.prod P))),
    a.IsChart J e → push e y = anchor H R T ⊗ₑ x ⊗ₑ 0

end Catalyst
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
