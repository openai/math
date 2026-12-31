module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Account
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Salary

/-!
# Warming a positive word

The local startup condition (`Register.Honors`) is a lower bound for
the earnings from an authorized parameter, at a pair of specified
prices in a context and its product.

A parameter may come with a trim. The tenant credential uses a shop
receipt for that trim; salability is with respect to a specified
shelf.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic
open scoped Ac

/-- No ink required. -/
def desk {g : Gear} (L : Shelf g.c) : Shop g.c :=
  ⟨L, fun _ => True⟩

abbrev Tenant {g : Gear} (L : Shelf g.c) {Y : g.N} (F : g.N)
    (T : g.c.Cut (Y ⊗ₒ F)) (x : Spigot Y) : Prop :=
  (desk L).Receipt F T x

/-- Startup assumptions weakening `Gear.On`: only need covers
for the cuts on the shelf. -/
structure Stock {g : Gear} (L : Shelf g.c) : Prop where
  ready : (desk L).Ready
  ranks (r : ℝ) (hr : 0 < r) : ∃ X, g.c.rank X = r

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {X Y Z : Wire g} {S : Type*}

abbrev Shelves (g : I → Gear) := ∀ i, Shelf (g i).c
abbrev Move (Y : Wire g) := ∀ i, Spigot (Y i)
abbrev Pair (X Y Z : Wire g) := ∀ i, Mor (X i ⊗ₒ Y i) (Z i)

abbrev pair (Y F : Wire g) : Wire g := fun i => Y i ⊗ₒ F i

def Light (U : UFrame I) (F : Wire g) : Prop :=
  ∀ᶠ i in U.f, (g i).c.rank (F i) = 1

def Earn (f : Pair X Y Z) (x : Move Y) (E : Plate g X) (H : Plate g Z) (i : I) :=
  (g i).c.fee (x i) (E i) (f i) (H i)

namespace Register

variable (p : Register U g S X) (q : Register U g S Y) (r : Register U g S Z)

def money : Pillar.Cash U where
  unit := p.crate.cash
  pos := Eventually.of_forall fun i => mul_pos
    (p.acct i).stall.width_pos (p.acct i).stall.unit_pos

/-- Warming condition.

For trims `T` that are almost large enough at price `b` for the payer
(with shortfall budget `δ`), the earnings from any tenant are at
least `w`, between context price `a` and product price `c`.
-/
def Honors (L : Shelves g) (f : Pair X Y Z) (a b c : S → ℝ) (δ w : ℝ) : Prop :=
  ∀ E G H, p.Full a E → q.Full b G → r.Full c H →
  ∀ (F : Wire g) (T : Plate g (pair Y F)) (x : Move Y),
    (∀ᶠ i in U.f, Tenant (L i) (F i) (T i) (x i)) →
    q.money.max δ (fun i => gap ((g i).c.wr (G i) (F i)) (T i)) →
      p.money.min w (Earn f x E H)

end Register

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
