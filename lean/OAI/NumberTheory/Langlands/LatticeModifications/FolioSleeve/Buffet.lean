module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Lace
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Active
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Shears.Roll

/-!
# Buffet: Sleeve via literal recipe at sibling

`Invoice` includes a `Receipt` for
the recipe, and economic credentials tied to this recipe.

The palette supplied to RankDeck in `helps`
is the initial palette (eligible singleton appointment).
`qualifies` deliberately allows a different palette, on the
same cards and expansion records. Weal supplies the
Augment guarantee.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open ArithmeticIntersections Arith Supply Solo CloudKitchen
open ArithmeticShtukas.Vitrine

set_option autoImplicit false

variable {I : Type} {U : UFrame I}

theorem pair_under {p : Shears U} {F : Face} (h : ({p.a} : Deck U).Under F) :
    p.pair.Under F where
  valid := p.valid (h.valid.tempo _ (Finset.mem_singleton_self _))
  nonempty := p.nonempty
  shape _ k := by rw [p.shape _ k]; exact h.shape _ (Finset.mem_singleton_self _)
  sub _ k := by rw [p.shape _ k]; exact h.sub _ (Finset.mem_singleton_self _)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [Reamp.{0}] [VelocityKit.{0}]
  {W : Palace S}

abbrev excipients (P : Pulp W) (p : Shears U) :=
  fun i => (W.bg.fuel S).rates P.sched (p.pair.tray i)

structure Invoice (P : Pulp W) (p : Shears U) (m) (b : Bias W.B.R) (n)
    (R : CloudKitchen.Roll (P.seat.actors I) n) : Prop where
  receipt : Receipt {p.a} p.pair (P.patch I) m n (P.seat.actors I) (fun _ => ())
    p.scheme.arity (fun j => ¬ p.scheme.Color j) (lace W.toWarehouse b) R
  qualifies {F : Face} : F.Nonempty → F ⊆ p.a.shape → ∃ vol,
    p.Weal (P.seat.years I) m n R.pages F (excipients P p) vol ∧
    ∀ w, F.White w → 0 < vol (fun j => (w j : ℝ))

structure Buffet (W : Palace S) : Prop where
  bias : Nonempty (Bias W.B.R)
  helps (P : Pulp W) {I : Type} {U : UFrame I} (p : Shears U) {F m} (b) :
    P.Viable → p.dim = S.clock.totalDim →
    (∀ i, (p.fan i : ℕ) = S.clock.totalDim) →
    P.RankDeck F {p.a} m →
    ∃ n R, Invoice P p m b n R

omit [VelocityKit] in
theorem Invoice.rankDeck {P : Pulp W} {p : Shears U} {m b n R}
    (i : Invoice P p m b n R) {F} (h : P.RankDeck F {p.a} m)
    {G : Face} (ne : G.Nonempty) (sub : G ⊆ p.a.shape) :
    P.RankDeck G p.pair n where
  ne := ne
  under := pair_under h.under
  covers := p.covers sub
  ok := i.receipt.big

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
