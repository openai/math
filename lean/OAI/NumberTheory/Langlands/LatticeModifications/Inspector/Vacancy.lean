module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Assay
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Vigil

/-!
# Physical vacancy in widths on era tickets

Unary orientation. At a watch, a page of physical expressions over epochs.
At year i, from **that year's epoch** use the actual badge copy page
at slot i (not the positive claim). Take its literal prefix of width d.
This is a physical page in width d.

These pages make candidates for sequences in `Attests` and `Approaches`.

The vacancy record also authenticates this year framing: coordinates aligned,
page genuine through zooms, number etc. Cf. Zenith certificates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector


open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

open Emolument
variable {y : ℕ → S.QuakeShape} (v : Vigil h.tape U y)

/-- Physical prefix at that year, pulled into any narrower aperture. -/
abbrev pane (d : ℝ) (c : v.Copy) (i : I) (A : Badges) (ok : d ≤ (v.gear i).c.W) :
    m.PassCut d (B.wire S (shade (v.a.back i) A)) :=
  (up _ ok).pull (c (v.year i) A i)

/-- Registry promises told year by year. -/
def Aligns (d : ℝ) (i : I) (A : Tokens) : Prop :=
  shade (v.a.back i) A.pay = wordAt (v.a.m i) A ∧
  (Cloud.normalize d : ℝ) ≤ (v.gear i).c.W

/-- Vacancy: currency-ready record of physical page in requested aperture.
Only meaningful on aligned words. -/
def vacancy (d : ℝ) (c : v.Copy) : Matter v.a.m d := by
  classical
  intro i A
  exact if ok : Aligns v d i A then ok.1 ▸ pane v _ c i _ ok.2 else ⊥

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
