module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Slit

/-!
# Physical annihilation assay

At a real width d. Wages for any positive-test plate claim must satisfy this test.
At fixed depth, see the proposed physical vacancy page.
On every ordinary marker:
1. Compare **preimages**: era-year plate through bill; physical vacancy stamp.
2. Widen the former; thus at the raw monetary port.
3. Require: close through the currency gate — *some* common message,
   within specified length errors on both sides.
4. Require this as gallery depth→∞ after year limits, errors→0.

This pins a claim at every slit on (any such) raw physical sequence.
For era authenticity see Inspector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open CategoryTheory.Langlands


open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ
open scoped WindowOp

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

variable (h)

/-- Real-width monetary pairwise test. -/
def Deciphers (d : ℝ) (w : Sigils)
    (S₀ : m.PassCut (Cloud.normalize d) (B.wire S w))
    (P : Sb ((m.armor.eye (Cloud.normalize d)).eval (m.step b w)))
    (u ε : ℝ) : Prop :=
  let v := Cloud.normalize d
  ∃ a t, (m.gate h.polished.back).Pair v.property (X := m.step b w) a t ∧
    rdist a ((m.stamp h.polished.back h.tuned v.property w).sp S₀) / v / u ≤ ε ∧
    rdist t (m.widen v P) / v / u ≤ ε

variable (r : ((m.script S).theme I).Records)

/-- Claim at real width d. -/
abbrev Claim (d : ℝ) := Plate ((h.plate.film.years (fun _ => d)).lamp r)

abbrev Matter (d : ℝ) :=
  ∀ (i : I) (A : Tokens), m.PassCut (Cloud.normalize d) (B.wire S (wordAt (r i) A))

/-- Physical assay: annual claim attested by sequence of physical vacancy pages. -/
def Attests (U : UFrame I) (f : Face) (x : Qty)
    {d : ℝ} (v : ℕ+ → Matter r d) (k : Claim h r d) : Prop :=
  ∀ A n, OrdMark (r.station U f) x A n →
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ᶠ i in U.f,
      Deciphers h d _ (v j i (A i))
        (((m.armor.eye (Cloud.normalize d)).eval.map
            (h.plate.actor.bill (r i) (A i))).pull (k i (A i)))
        ((r.station U f).unit n i) ε

/-- Include smaller claim through a slit. -/
abbrev expand {d W : ℝ} (p : 0 < d) (le : d ≤ W) (k : Claim h r d) : Claim h r W :=
  fun i A => m.A.op.wind (wn_le p le) (X := yearWire h r i A) (k i A)


/-- The actual specialization of a banner (or year's portrait). -/
abbrev window {d : ℝ} (o : I → Ribbon m.outpost S) (z : ℚ) : Matter r d :=
  fun i A => genRed _ (o i z (wordAt (r i) A))

/-- On currency pages, physical vacancy converges to the horizontal
(year-dependent) portrait window. A physical meaning of the pinning.
`stamp` multiplies length by ribbon. -/
def Approaches (U : UFrame I) (f : Face) (x : Qty)
    {d : ℝ} (v : ℕ+ → Matter r d) (w : Matter r d) : Prop :=
  ∀ A n, OrdMark (r.station U f) x A n →
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ᶠ i in U.f,
      rdist (v j i (A i)) (w i (A i)) * (B.fuel S).ribbon (wordAt (r i) (A i)) /
        (Cloud.normalize d) / (r.station U f).unit n i ≤ ε

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
