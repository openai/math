module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Single
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Averaging
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Revision
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Recovery
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Winnings

/-!
# Contact anchors

The recovery statement in the hardware model. `Law` is for a realization
donor with evaluation roster `μ`. Use sample rank unit throughout.
The fees entering pressure are ambient array lengths; the product
fields certify these offers actually reside in the ordinary library.
`Duet.bill` is the length/unit/width on the section side. See
`Guarantee.recovery` for the inequality (`Guarantee` takes positive
part internally).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Anchor Filter _root_.Topology
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p} {E : Type*}

open PressureRoots

variable {a : S.QuakeShape} (b : Banner l a)
variable {n : Bower l a} {m : Mode n}
variable (e : Episode I l a) (r : Station I l (fun _ => a)) (μ : E → f.Single)

abbrev home := pages r e.A μ

/-- Arrays for the contact pressure. -/
def ticket (Ω : Plaque S) (t : ℝ) : Ticket (r.poses e.A) :=
  fun n => {s | r.Quay e.A n s.1 s.2 ∧ s.2.Linked b.x b.z b.w t Ω}

def fees (Ω : Plaque S) (t j : ℝ)
    (u : (home e r μ).arrays e.U (ticket b e r Ω t)) (i : I) (x : E) : ℝ :=
  rk ((home e r μ).bid u.1 i x (j*t)) / (home e r μ).unit i

def rhs (Ω : Plaque S) (t j c η : ℝ) (P : ℝ) : ℝ :=
  e.sigma * area Ω * e.fore b (j-c) - (e.expect b Ω j t - P) / (c*t) - η

variable {b μ e r} {Ω : Plaque S}

structure Displays
    (part : Partition b.x b.z e.X e.Y e.A)
    (D : Duet b r e.X e.Y μ)
    (Ω : Plaque S) (t : ℝ) : Prop where
  left : D.left.Keeps e.U (Bank.double.tier r e.X)
    (r.s0.wage r.x ⊤ e.X) b.root b.w b.j
  right : D.right.Keeps e.U (Bank.double.tier r e.Y)
    (r.s0.wage r.x ⊤ e.Y) b.root b.w b.j
  product_packed : (home e r μ).Packed e.U (loose r e.A) (D.product part)
  laced : Laced r μ
  product_covers : (home e r μ).Covers (U := e.U) (fun _ => ticket b e r Ω t) (D.product part)

structure Run (k : Card b m Ω)
    (part : Partition b.x b.z e.X e.Y e.A)
    (D : Duet b e.r e.X e.Y μ)
    (t j c η w : ℝ) : Prop extends Displays (e := e) part D Ω t where
  actual : k.Play e.U (k.actual e.r.v)
  recovery {ι : Type} [Fintype ι] {s : ι → b.Stall e.r.v} :
    k.Play e.U s →
      Guarantee e.U (fees b e e.r μ Ω t j)
        (D.bill (k.plaint s) e.A) w (rhs b e Ω t j c η)

def Mild (e : Episode I l a) : Prop := Single e.r e.X ∧ Single e.r e.Y

/-- Anchor recovery through all widths, uniformly in evaluation. `D`
specifies how far in aperture `b.j` (see `Episode.Thru`): proportional to
total chip width (lesser of X,Y) and minimum panel speed bound, at
fixed donor, node, compact palette.

Cards, stable templates and width threshold are before choosing any episode
(chip configuration with bounded total width and sigma, speed regime).
For any valid mild episode, tags timed for the targets, there are
joint representatives with the stack-length guarantee for any play. -/
def Law (μ : E → f.Single) (l : S.Scope p) (D : Daylight S) : Prop :=
  ∀ ⦃a⦄ ⦃b : Banner l a⦄ ⦃C r⦄, b.Law C r →
  ∀ {n}, n.Supports b → ∀ (m : Mode n) (Ω : Plaque S)
    (G : Finset (Subgroup l.J)),
    (∀ K ∈ G, IsCompact (K : Set l.J)) →
    ∀ (M Q : ℝ) {j c t η : ℝ},
    0 < c → c < j → j < b.j → 0 < t → 0 < η →
    ∃ w > c*t, ∃ k : Card b m Ω, k.Spacious G ∧ Stable k ∧
      ∀ {I} (e : Episode I l a) (h : e.Valid b C),
        Mild e → e.Thru b C r D → e.total ≤ M → e.sigma ≤ Q →
        b.Timed m k.H e.U e.r.v →
        ∃ L : Duet b e.r e.X e.Y μ, Run (e := e) k h.partition L t j c η w

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
