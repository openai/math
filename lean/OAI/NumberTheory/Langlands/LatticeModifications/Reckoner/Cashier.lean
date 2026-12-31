module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Tailor
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Shutter

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands

open scoped Ac WindowOp

/-- Strict kernel criterion for physical signed pages (formal bundles over C.op). -/
structure Strict {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [GenericKit.{0}] {K U V : FB C}
    (i : Mor K U) (r : Mor U K) (δ : Mor U V) : Prop where
  split : i ≫ₐ r = aid K
  kernel : ((gen C).map i).range = ((gen C).map δ).ker
  window (w : ℝ) : ((win w).map i).range = genRed w (((gen C).map δ).ker)
  universal {X} (f : Mor X U) : f ≫ₐ δ = 0 → f ≫ₐ r ≫ₐ i = f

open scoped Ac WindowOp
open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Dust

set_option autoImplicit false

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {d : Podium B} (t : Issuer d) (b : d.R.Back)
variable {g : Foundry B S} (s : g.Shop) (r : (B.script S t.sys).Record)

local notation "J" => d.speaker b
local notation "χ" => s.chart t.tailor r

attribute [local instance] Podium.minusQ

/-- Physical window of a raw cut: the A-window of its `t.bullet` generic subobject,
converted from coupon orientation to section orientation. -/
abbrev cash {X : B.N.op} (a : t.sys.op.pred X) (w : ℝ) :
    Sb (win w (J (d.wire X))) :=
  (genRed w (t.bullet.onto X.unop a)).op

/-- Compatibility with active specialization after widening. -/
def CashPairs : Prop :=
  ∀ {X : B.N.op} (a : t.sys.op.pred X) (v : Size),
    (d.gate b).Pair v.prop (cash t b a v)
      ((d.A.op.widen v).sb ((t.tailor.special v).sp a))

/-- Physical columns at the literal signed page of the era actor (woven through its chart).
`J` means Speaker. Apply it to everything, including the mill matrices and products. -/
structure Cashed : Prop where
  -- Ordinary and signed products; assertions in the passive wire category.
  valid : (χ).Valid r.tray.badges
  pairs : CashPairs t b
  -- The actual quotient, through every window.
  nulls {ι : Type} [Fintype ι] (A : ι → Badges) (H w) : (∀ i, A i ⊆ r.tray.badges) →
    (J).map ((χ).terms H A).up ≫ₐ (J).map ((χ).termsπ H A) = aid _ ∧
    ((win w).map ((J).map ((χ).termsπ H A))).ker =
      cash t b (g.nulls t.sys r H A) w
  ink (c : Cell Badge) (w) : c.Fits r.tray.badges →
    ((win w).map ((J).map ((χ).col c).down)).pull
      ((win w).map ((J).map ((χ).weave.inc c))).range =
      cash t b (g.ink t.sys r c) w
  -- Strict kernel of the matrix over FB. In particular its range
  -- through any width is the reduction of the genuine generic kernel.
  strict (c : Cell Badge) : c.Fits r.tray.badges →
    Strict ((J).map ((χ).weave.inc c)) ((J).map ((χ).weave.retract c)) ((J).map ((χ).mill.cell c).d)

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
