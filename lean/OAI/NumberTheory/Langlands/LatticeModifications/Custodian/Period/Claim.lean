module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Bought
public import OAI.NumberTheory.Langlands.Twine

/-!
# License claim

In unary periods, pay a twist of n chipped buttons earning fee a/n at
width w/n. Authorize chips yearwise. Widths of chips are exact; the
number n may vary arbitrarily.

This file gives a criterion ensuring this authorizes annual earnings.
In particular, it suffices if chips are bought using panel coupons
at the chipped price. Other criteria (including the horizontal one)
can plug in here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply
open scoped Ac
open Pillar (Orchard Annual Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}
  {s : Station I} {h : Holders p} {O : Orchard σ}
  (q : Period s h O)

/-- Bookery in addition to good period properties. -/
structure Bank : Prop extends q.Good where
  slots : s.F.slots.Nonempty
  binding : ∀ᶠ i in s.U.f, (q.b i).Valid (q.D.tray i).badges

/-- For each number of chips, predicate authorizing one chip. -/
abbrev Claim (M : Machine I) :=
  ℕ → ∀ i, (M.book i).Authorization

def portion (w : Qty) (m : Claim M) : Claim M :=
  fun n i A v => Tokens.Steps A ∧ Tokens.width A = (n:ℚ)⁻¹ • w ∧ m n i A v

/-- Twist allowed by claim. -/
def Lodged (s : Station I) (w : Qty) (m : Claim M)
    (B : I → Tokens) (x : Button M B) : Prop :=
  ∀ᶠ i in s.U.f, ∃ n, (M.book i).Twisted (portion w m n i) n (B i) (x i)

/-- Authorize a chip move on a badge if represented by an authorized token move. -/
def tags (w : Qty) (m : Claim M) (n : ℕ) (i : I) : (q.b i).Authorization :=
  fun β y => ∃ A ⊆ (s.K i).tokens, Tokens.pay A = β ∧
    ∃ v, Sync (Spigot (N := M.N i)) v y ∧ portion w m n i A v

/-- All tagged chips earn in their episodes. -/
def Insured (w : Qty) (a : O.Fee) (m : Claim M) : Prop :=
  ∀ᶠ t in s.U.f, ∀ n : ℕ, 0 < n → ∀ β, q.ok t β → β.width = (n:ℚ)⁻¹ • w →
    ∀ y : Move (q.b.v β), (∀ᶠ i in (q.year t).f, q.tags w m n i β (y i)) →
      (q.wallet t β).Authorized O (holders h) (q.pigment β) ((n:ℝ)⁻¹ • a) y

/-- Use yearwise panel. -/
def buy (a : O.Fee) (i) : (M.book i).Authorization :=
  fun A => Bought (g := h.gears i) (holders h i) (q.panel a i A)

def receipt (a : O.Fee) : Claim M :=
  fun n => q.buy ((n:ℝ)⁻¹ • a)

structure Bonded : Prop where
  insured (a) : O.Valid a → ∀ w, q.Insured w a (q.receipt a)
  paid {w a m B x} : s.F.White w → O.Live (q.annual.ink w) a → PlainPage s B →
    q.Insured w a m → Lodged s w m B x →
      q.annual.License x O.native 0 (q.annual.ink w) a

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
