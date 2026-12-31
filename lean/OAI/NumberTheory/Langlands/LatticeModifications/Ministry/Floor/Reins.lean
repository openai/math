module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Package
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Trader
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Caller

/-!
# Unary orders at the pricing station

Compatibility of either unary policy with a caller. Independent
of mask pick.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : Roster} {B : Wall.Shape r} {v : Arena B M}


namespace Floor
variable {x : Pod B M} (Q : Floor v.wheel h e)
  (π : e.P.O.Prices x.P)

abbrev yawRate (b : x.P.Yaw) : e.P.O.Fee :=
  π.read (x.P.costs.cost (qr b))

/-- Unary policy realizes the caller's fees, rays, and winnings.
Both plate comparisons are on the literal labels. The station knobs
in the license must be those of the wheel, not just the Pod's. -/
structure Reins (d : Bool) (c : Caller x L) : Prop where
  face : x.F = (wing v.wheel s d).F
  frame : x.edict.st.U = v.wheel.U
  kit : x.edict.st.K = v.wheel.K
  dim : e.P.O.dim ≤ c.dim
  prices : π.Good
  ink (w : Qty) : π.pigment (x.edict.st.here w) = (Q.unary d).annual.ink w
  high (b) : c.fee.cut b false = (Q.unary d).annual.plate 0 (yawRate π b)
  low (b) : c.fee.cut b true = (Q.unary d).annual.lo 0 (yawRate π b)
  ray {b z k} : c.rays b z k →
    ∃ t : ℝ, 0 ≤ t ∧ yawRate π b = (fun _ => t) ∧
      (k = true → Q.W ≤ t) ∧
      ∀ᶠ i in v.wheel.U.f, ∀ X,
        z.acts ⟨L,v.mask⟩ i X = ((h i).alpha t).app _

  win {w b Y} (z : Pillar.Button M Y) : x.edict.head.live w b → c.win w b z →
    Q.Agent d z ((Q.unary d).annual.ink w) (yawRate π b)

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
