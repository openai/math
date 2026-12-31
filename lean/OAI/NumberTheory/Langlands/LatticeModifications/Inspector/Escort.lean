module

public import OAI.NumberTheory.Langlands.LatticeModifications.Backdrop.Opals.Opal
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Oriel

/-!
# Banner visits for approval of horizontal vanishing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector


open Filter Supply KH Filigree

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {o : Outpost B}
  {I : Type} {U : UFrame I}
  {W : WireSys B.N}

/-- An opal portrait and a family of point stamps proposing to
generate it. On the positive markers. The wire system isn't
necessarily that of the donor where an observation is made. -/
structure Banner (B : Backdrop) (S : FieldSetup F) (W : WireSys B.N) where
  opal : B.Opals S W
  M : Type
  stamp : M → B.Opals S W

/-- A yaw visit at a word. Sup is *at the Wire*, before
specialization. -/
abbrev Banner.ink (b : Banner B S W) (L : Finset b.M) : B.Opals S W :=
  fun z w => L.sup fun m => b.stamp m z w

variable {α : Type}

abbrev raise [Fintype α] (b : α → Banner B S W) : B.Opals S W :=
  Finset.univ.sup fun i => (b i).opal

/-- Multiple banners: use a list of stamp indices per piece. -/
abbrev Lists (b : α → Banner B S W) := ∀ i, Finset (b i).M

abbrev ink [Fintype α] (b : α → Banner B S W) (L : Lists b) : B.Opals S W :=
  Finset.univ.sup fun i => (b i).ink (L i)

variable {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {g : Rise l Unit}

/-- Explanation of a campaign ribbon for a stationary terrain: there
is a banner from some Wire such that

* Its opal visits the given ribbon.
* Its stamps are for point jobs on-center.
* On each lively ordinary year test:
  - Upon visiting, each individual stamp has the right Wax.
  - **One-sided cover**: some finite join of stamps covers the
    banner opal up to rank tolerance.

We aim to show that this indeed gives compatibility in the
actual specialized windows, with density in genuine point receipts
before specializing (even any finite joint), and that campaign
ribbons have such explanations, if only at the same Wire.
-/
structure Escort (d : Deck U) (t : Terrain l y) (f : Face) (j : ℕ)
    (a : District g) (rate : ℚ)
    (r : Ribbon o S) (e : W.Emb o.sys)
    (b : Banner B S W) (s : b.M → Sprig g) : Prop where
  visit : b.opal.visit e = r
  lights m : Candle a.Y (s m) ∧ Earns a.toll (s m)
  wax {x z A n} : XP.Live f rate x z → 0 < z → Tier d f 3 x A n →
    ∀ m, WaxYears d (fun _ => t) ((s m).fleck _ j) z
      (fun i => (b.stamp m).visit e z (glyph d A i))
  cover {x z A n} : XP.Live f rate x z → 0 < z → Tier d f 3 x A n →
    ∀ ε : ℝ, 0 < ε → ∃ L, ∀ᶠ i in U.f,
      gap (b.opal z (glyph d A i)) (b.ink L z (glyph d A i)) ≤
        ε * t.unit B.gears (glyph d A i)

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
