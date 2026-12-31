module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Clock
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Coffer
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Hue
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Charge

/-!
# Aura

The PC activation output:

* The pressure law for a speaker's physical film, under
  reservation for paying a unary fee.
* Ready and charging laws on coffers.
* Even outside activation, aperture deadline horns (at any
  positive rational aperture).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

open LongBridge Pillar
variable [Serre.Available.{0}]

abbrev Scope (Ω : Worth.Mask S) := LongBridge.Scope (Worth.mass Ω) Ω

variable (Q : Ministry.Floor r h e) (paint : Worth.Paint S r)

abbrev plateGlass := prism r (dial Q) Q.screen Ω

/-- The chest at this unary fee. -/
abbrev chest (d : Bool) (f : e.P.O.Fee) :=
  coffer r (dial Q) Q.screen Ω (e.toll d f)

/-- Deadlines charged. -/
def deadlines (d : Bool) (f : e.P.O.Fee) (n : ℕ) (K : Worth.Mask S) (j : ℝ) :
    Vault L :=
  fun k => Q.screen
    (e.coupon n K j (if k then addC (e.via d f) Q.W else e.via d f))

def schedule (T : Scope Ω) (d : Bool) (f : e.P.O.Fee) (j : ℝ)
    (t : T.R.T) (m : T.R.M t) : Vault L :=
  deadlines Q d f t.1 (T.cell m) j
structure Aura : Prop where
  billed {a x m c} : Speaking r x a m c → Precise r x a →
    ∀ {d f j}, Fund Q paint d f x j →
      ∃ w : Pane.Law, w.ok j ∧
        (plateGlass Q (e.toll d f) a).film.View (Worth.mass Ω) w ∧
        ∀ k, w.ok k → w.B k = c / Q.W * e.O.gross (paint (r.here x,k))
  live {x b} : Audience r x b → ∀ d {f}, e.P.O.Valid f → (chest Q d f x b).Live
  charged {x b} : Audience r x b → ∀ {d f} {j : ℚ}, Fund Q paint d f x j →
    ∀ T : Scope Ω,
      (chest Q d f x b).Charged (clock e) T j (schedule Q T d f j)
  horn {x b} : Audience r x b → ∀ d {f}, e.P.O.Valid f →
    ∃ H ≥ 0, ∀ j : ℚ, 0 < j → ∀ᶠ n in atTop, ∀ K (z : Receipts M b), Receipts.Valid r.U z →
      let v := deadlines Q d f n K j
      (chest Q d f x b).cabin.Horn (clock e) j K n H (v.cutAt r.U z false) (v.cutAt r.U z true)

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
