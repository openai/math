module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor

/-!
# Reckoning: plate valuation on marked packets
Interface to engine.
A stamping assigns each term a marker; its mass uses rank times financial
marker unit. If this tends to c, plate quotes on plain marks carry over at
c times the rate. Fix any receipt: claim is then a lattice map (up to subtle
differences) and respects compatible scalar actions.

This requires no payment or squeezing properties of the plates. Changing
receipts only works on sufficiently tight plates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} (s : Station I)

abbrev Stamping (a : Batch M.N) := ∀ i, (a i).idx → Marker

variable {a : Batch M.N}

namespace Stamping

def mass (m : Stamping a) (i : I) : ℝ :=
  ∑ j, (M.bench i).rank ((a i).term j).aux * (s.s i).unit (m i j)

def Valid (m : Stamping a) :=
  ∀ᶠ i in s.U.f, ∀ j, (s.K i).Marked (word ((a i).term j)) (m i j) ∧
    (m i j).slots = s.F.slots ∧ s.Gate (m i j)

end Stamping

variable {p : Lamps M}

def Both {X : ∀ i, (p i).C} (U V : ∀ i, Sb (X i)) :=
  Subtle s p U V ∧ Subtle s p V U

def feeQuote (P Q : Plate p) (r : Receipts M a) (i : I) : ℝ :=
  (p i).ν ((P.claim r i).defect (Q.claim r i))

structure Reckoning (p : Lamps M) (x : Qty) (r : Receipts M a) : Prop where
  top : Both s ((⊤ : Plate p).claim r) (fun _ => ⊤)
  bot : Both s ((⊥ : Plate p).claim r) (fun _ => ⊥)
  max (P Q : Plate p) : Both s ((max P Q).claim r) (fun i => P.claim r i ⊔ Q.claim r i)
  min (P Q : Plate p) : Both s ((min P Q).claim r) (fun i => P.claim r i ⊓ Q.claim r i)
  push (P : Plate p) {k} : Compat s k → Both s ((P.push k).claim r)
    (fun i => ((k i).app _).push (P.claim r i))
  pull (P : Plate p) {k} : Compat s k → Both s ((P.pull k).claim r)
    (fun i => ((k i).app _).pull (P.claim r i))
  order {P Q : Plate p} : OrdLE s x P Q → Subtle s p (P.claim r) (Q.claim r)
  rate {P Q : Plate p} {d} :
    (∀ A m, OrdMark s x A m → Tendsto (plateQuote s P Q A m) s.U.f (𝓝 d)) →
      ∀ {c} {g : Stamping a}, Stamping.Valid s g → Tendsto (Stamping.mass s g) s.U.f (𝓝 c) →
        Tendsto (feeQuote P Q r) s.U.f (𝓝 (d*c))
  bound {P Q : Plate p} :
    (∀ A m, OrdMark s x A m → ∃ c, ∀ᶠ i in s.U.f, plateQuote s P Q A m i ≤ c) →
      ∃ c, ∀ᶠ i in s.U.f, feeQuote P Q r i ≤ c

def Reckons (p : Lamps M) :=
  ∀ {x a}, Swarm s x a → ∀ {r : Receipts M a}, Receipts.Valid s.U r → Reckoning s p x r

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
