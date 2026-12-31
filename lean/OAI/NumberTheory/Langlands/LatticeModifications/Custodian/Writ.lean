module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Claim

/-!
# A representation of a license by authorized chips

Unlike a bare license this can be passed to a new issuing authority:
there is no dependence on prices used at *other* fees in this
representation, only on the price paid at the chipped fee. Also, one
may raise repeatedly while retaining a representation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac
open Pillar (Orchard Annual Button)

namespace Wallet

open Mirror Epic

variable {I : Type} {U : UFrame I} {g : I → Gear} {M : Books g} {σ : Type}

/-- Composition tree. xfee and price are the terms at each leaf. -/
inductive Braid (O : Orchard σ) (p : Wallet U g O.S M)
    (L : Shelves g) (x : Badges → σ → ℝ) (ok : Badges → Prop)
    (xfee : σ → ℝ) (price : O.Fee) :
    ℕ → ∀ A, Move (M.v A) → Prop where
  | leaf {A w} : ok A → x A = xfee → (p A).Authorized O L (x A) price w →
      p.Braid O L x ok xfee price 1 A w
  | mul {A B C m n v w y} :
      CatWords A B C →
      (∀ᶠ i in U.f, y i = Spigot.twine ((M i).mul A B C) (v i) (w i)) →
      p.Braid O L x ok xfee price m A v → p.Braid O L x ok xfee price n B w →
        p.Braid O L x ok xfee price (m + n) C y

/-- Representation at total terms (pigment z and fee b), in one episode. -/
def Spell (O : Orchard σ) (p : Wallet U g O.S M)
    (L : Shelves g) (x : Badges → σ → ℝ) (ok : Badges → Prop)
    (z : σ → ℝ) (b : O.Fee) (A : Badges) (w : Move (M.v A)) : Prop :=
  ∃ n : ℕ, 0 < n ∧ p.Braid O L x ok ((n : ℝ)⁻¹ • z) ((n : ℝ)⁻¹ • b) n A w

end Wallet
namespace Period

variable
  {I : Type} {M : Machine I} {p : Lamps M} {σ : Type} {s : Station I}
  {h : Holders p} {O : Orchard σ} {B : I → Tokens}

/-- Representation episodewise. -/
def Writ (q : Period s h O) (z : σ → ℝ) (a : O.Fee) (x : Button M B) : Prop :=
  ∀ᶠ t in s.U.f, let β := (B t).pay
    ∃ y : Move (q.b.v β),
      (∀ᶠ i in (q.year t).f, Sync (Spigot (N := M.N i)) (x i) (y i)) ∧
      (q.wallet t).Spell O (holders h) q.pigment (q.ok t) z a β y

class WritKit : Prop where
  license
      {I : Type} {M : Machine I} {p : Lamps M} {σ : Type} {s : Station I}
      {h : Holders p} {O : Orchard σ} {B : I → Tokens}
      {q : Period s h O} {z a} {x : Button M B} :
    q.Bank → PlainPage s B → O.Live z a → q.Writ z a x →
      q.annual.License x O.native 0 z a
  raise
      {I : Type} {M : Machine I} {p : Lamps M} {σ : Type} {s : Station I}
      {h : Holders p} {O : Orchard σ} {B : I → Tokens}
      {q : Period s h O} {z a c} {x : Button M B} :
    q.Bank → PlainPage s B → O.Live z a → q.Writ z a x → O.Live z c → a ≤ c →
      ∃ y, q.annual.Beats x y ∧ q.Writ z c y

end Period
end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
