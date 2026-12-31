module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.WP
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Wallet
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Sync
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit

/-!
# Year booklet

Given a binder of quotes (a page per badge-word),
choose a price sticker on each token-word. Needs holders (gear/lamp
observation data) but doesn't assume reads are coherent or stickers
are reached.

* `Reads`: token aligned with a fixed badge-word during an era.
* `Booklet.pin`: panel recipe.
* `pin_sync`: tags give era stickers at stable data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac

abbrev CutSync {g : Mirror.Gear} :=
  @Sync _ g.c.Cut

abbrev holders {I : Type} {M : Machine I} {p : Lamps M} (h : Holders p) :
    Shelves h.gears :=
  fun i => (h i).shelf

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}

/-- Era read. -/
structure Reads (b : Books h.gears) (V : UFrame I) (A : I → Tokens) (α : Badges) : Prop where
  paid : ∀ᶠ i in V.f, (A i).pay = α
  page : ∀ᶠ i in V.f, M.V i (A i) = (b i).v α

/-- A multiplication reads as a multiplication. -/
def ReadsMul (b : Books h.gears) (V : UFrame I) (A B C : I → Tokens) (α β γ : Badges) : Prop :=
  ∀ᶠ i in V.f,
    ArrowEq ((M.book i).mul (A i) (B i) (C i)) ((b i).mul α β γ)

open Classical in
def reseat {g : Mirror.Gear} {X : g.N} (Y : g.N) (u : g.c.Cut X) : g.c.Cut Y :=
  if e : X = Y then e ▸ u else ⊤

lemma reseat_sync {g : Mirror.Gear} {X Y : g.N}
    (e : X = Y) (u : g.c.Cut X) : Sync g.c.Cut (reseat (g := g) Y u) u := by
  subst Y
  rw [reseat, dite_eq_left rfl]
  exact .refl

lemma reseat_sal {g : Mirror.Gear} {L : Mirror.Shelf g.c}
    {X : g.N} {u : g.c.Cut X} (hu : L.sal u) (Y : g.N) :
    L.sal (reseat (g := g) Y u) := by
  unfold reseat
  split
  · subst Y; exact hu
  · exact L.top Y

/-- One page per badge-word. -/
structure Booklet (h : Holders p) (b : Books h.gears) (S : Type*) where
  page (α : Badges) (i : I) : Account (h.gears i) S ((b i).v α)

namespace Booklet

variable {b : Books h.gears} {S : Type*} (l : Booklet h b S)

def wallet (V : UFrame I) : Wallet V h.gears S b :=
  fun α => ⟨l.page α⟩

def sticker (V : UFrame I) (α : Badges) (a : S → ℝ) :=
  (l.wallet V α).sticker (holders h) a

/-- Price tag. -/
def pin (v : I → UFrame I) (a : I → S → ℝ) : h.Panel :=
  fun i (A : Tokens) =>
    reseat (g := h.gears i) (M.V i A)
      (l.sticker (v i) A.pay (a i) i)

lemma pin_sal (v : I → UFrame I) (a : I → S → ℝ) (U : UFrame I) :
    (l.pin v a).Sal U := .of_forall fun i (A : Tokens) =>
  reseat_sal (g := h.gears i) ((l.wallet (v i) A.pay).sticker_sal (holders h) (a i) i) (M.V i A)


lemma pin_sync {V : UFrame I} {A : I → Tokens} {α : Badges}
    (r : Reads b V A α)
    {v : I → UFrame I} (ev : ∀ᶠ i in V.f, v i = V)
    {a : I → S → ℝ} {w : S → ℝ} (ea : ∀ᶠ i in V.f, a i = w) :
    ∀ᶠ i in V.f, Sync (h i).c.Cut ((l.pin v a).on A i) (l.sticker V α w i) := by
  filter_upwards [r.paid, r.page, ev, ea] with i pa e ei ew
  change Sync _ (reseat (g := h.gears i) _ (l.sticker (v i) (A i).pay (a i) i)) _
  rw [pa, ei, ew]
  exact reseat_sync (g := h.gears i) e.symm _


end Booklet

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
