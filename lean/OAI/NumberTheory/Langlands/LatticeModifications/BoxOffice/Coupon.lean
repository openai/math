module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Ceremony
public import OAI.NumberTheory.Langlands.Plaques.WeightAction
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Formula
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market

/-!
# The award window

We want paired peak appointments paid using specific quantities
of marker palette coupons. We'll work one side at a time on the
pricing and assemble through chamber geometry (`Mandate`, `Eagle`).

Here: pass from the maker guarantee on single coins at the window
to a full run of awards all at the same rig. Everything happens at
every sufficiently high rig, so we retain cofinality for geometry and
other requests. We also keep redemption at all verified stamps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
open Wall Filter

variable {R : Roster}

/-- One coin we can pay. -/
structure Token (D : Setting R) where
  U : Set D.Stone
  coin : D.Coin U
  small : D.plaques.diagram ⁻¹' U ∈ D.plaques.small

variable {D : Setting R}

abbrev Token.weight (t : Token D) : D.plaques.weights :=
  D.plaques.chip t.small

/-- A weight that can be paid with tokens. -/
def Spanned (w : D.plaques.weights) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → Token D) (c : I → ℂ), w = ∑ i, c i • (f i).weight

variable {S : Shape R} {σ : Type} [Finite σ]

/-- An award at a specified rig. -/
structure Slip (A : Ordnance S) (d : Dial S σ) (X : A.Rig) where
  v : ((A.alcove d).q X).E
  w : ((A.alcove d).q X).E
  s : ((A.alcove d).q X).desk.Script

/-- Price list for paying weights, at any stamp. -/
abbrev Redemption (A : Ordnance S) (d : Dial S σ) :=
  (A.alcove d).Stamp → A.D.plaques.weights →ₗ[ℂ] ℂ

variable {A : Ordnance S} {d : Dial S σ} {X : A.Rig}

abbrev Slip.award (g : Slip A d X) : A.Award d :=
  ⟨X, g.v, g.w, g.s⟩

variable (m : Brocade S) (c : m.Seal A.D) (n : ℕ+) (a : Regalia S.Panel)
  (u : S.Panel → σ → ℝ) (pay : Redemption A d)

/-- Wins for this coupon; anyone with verified stamp can redeem. -/
structure Honors (t : Token A.D) (g : Slip A d X) : Prop where
  valid : g.award.Valid n
  star : g.award.Star a u
  price : m.Prices c n t.U X g.award.fee
  redeem {μ} : (A.alcove d).Trusted μ → g.award.inspect μ = pay μ t.weight

def Serves : Prop :=
  ∀ t, ∀ᶠ X in atTop, ∃ g : Slip A d X, Honors m c n a u pay t g

theorem Serves.simultaneous {m c n a u} {pay : Redemption A d}
    (h : Serves m c n a u pay)
    {ι : Type} [Finite ι] (t : ι → Token A.D) :
    ∀ᶠ X in atTop, ∃ g : ι → Slip A d X, ∀ i, Honors m c n a u pay (t i) (g i) := by
  filter_upwards [eventually_all.mpr (fun i => h (t i))] with X g
  exact Classical.skolem.mp g

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice

/-! ### Redeemable invoices

The guarantee exported by the box office along with a paid appointment. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
open Wall Peak

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
  {A : Ordnance S} {d : Dial S σ} {X : A.Rig}

/-- This invoice charges the redemption price of this weight. At any
trusted evaluation. -/
structure Paid (pay : Redemption A d) (w : A.D.plaques.weights)
    (p : Invoice ((A.alcove d).q X).dir) : Prop where
  eligible : p.Eligible
  redeem {μ} : (A.alcove d).Trusted μ → p.read (μ X) = pay μ w

variable {m : Brocade S} {c : m.Seal A.D} {n : ℕ+} {a : Regalia S.Panel}
  {u : S.Panel → σ → ℝ} {pay : Redemption A d}

theorem paid {I : Type} [Fintype I] (t : I → Token A.D)
    (g : I → Slip A d X)
    (hg : ∀ i, Honors m c n a u pay (t i) (g i))
    (r : I → ℂ) :
    Paid pay (X := X) (∑ i, r i • (t i).weight)
      ⟨I, .univ, fun i => (g i).s, r⟩ := by
  refine ⟨fun i _ => (hg i).valid.eligible, ?_⟩
  intro μ hμ
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, ← (hg i).redeem hμ]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
