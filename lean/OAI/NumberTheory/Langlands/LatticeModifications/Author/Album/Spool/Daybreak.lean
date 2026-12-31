module

public import OAI.NumberTheory.Langlands.LatticeModifications.Unshift
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Metal
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Collect

/-!
# Reading the width-limit Ward through actual endomorphisms

Cost can be any cost. When scalar, we have in mind a
row-by-row interpretation through Sunshaft, using
the `requested` theorem to remember that interpretation
in the width limit.

Row and width-limit actions are on the displays.
There is *also* factorization of the revival (not the action)
through seals (Encore).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open Supply _root_.Filter Lander Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Collapse.Mark _root_.CategoryTheory
open scoped Ac NNRat

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {border : Legend.Patch l}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D} {b : Album x U} {a : b.Snap}
    [Serre.Available.{0}]
    (r : Spool x U V) (p₀ : a.Photo)

set_option backward.isDefEq.lazyProjDelta false -- for performance

/-- Tills of the bundle (independent of seal mode). -/
abbrev paidTills (z) (P' : r.Pack p₀ z) := (r.board p₀ z P' .finite).T

abbrev Light (z) (P' : r.Pack p₀ z) :=
  @Till.Sunlight _ _ _ _ V (r.paidTills p₀ z P')
    (inferInstanceAs (Module ℚ≥0 (p₀.counter z).E))

structure Daybreak (z) (Y : r.Mints p₀ z) : Prop extends r.Encore p₀ z Y where
  light : r.Light p₀ z (r.pays p₀ z Y)

abbrev Remind (z) (Y : r.Mints p₀ z) (e : (p₀.counter z).E) :=
  ∀ j, (r.depot p₀ z j).Unshift (Y j) e → Prop

/-- Merger endomorphism with row-wise pedigree g. -/
def Remembered (z) (Y : r.Mints p₀ z) (e) (g : r.Remind p₀ z Y e) : Prop :=
  ∃ σ u, Till.Daylight V (r.paidTills p₀ z (r.pays p₀ z Y)) e σ u ∧
    ∀ᶠ j in V.f, (r.depot p₀ z j).ReturnsBy (Y j) e (g j)
      ((r.depot p₀ z j).invoice (Y j)) (σ j)

variable {r p₀}

/-- If eventually we can unshift in such a way that g holds,
there are endomorphisms σ in the rows and u in the width limit,
with σ actually coming from such unshifts (eventually).
`Daylight` means not only that u is an enhanced endomorphism from σ
but also that it lifts the marking at this cost.
By `light.ward_daylight`, for any positive rational multiple
of top this gives the same Ward. -/
theorem Daybreak.requested {z Y} (h : r.Daybreak p₀ z Y)
    {e} {g : r.Remind p₀ z Y e} (w : ∀ᶠ j in V.f, ∃ i, g j i) :
    r.Remembered p₀ z Y e g := by
  let T := r.paidTills p₀ z (r.pays p₀ z Y)
  let X j := EndId (T j).home.C
  let G j (s : X j) := (r.depot p₀ z j).ReturnsBy (Y j) e (g j)
    ((r.depot p₀ z j).invoice (Y j)) s
  let Xinh (j) : Nonempty (X j) := ⟨𝟙 _⟩
  let σ j := Classical.epsilon (G j)
  have hg : ∀ᶠ j in V.f, G j (σ j) :=
    (h.certified.and w).mono fun _ ⟨c, w⟩ =>
      Classical.epsilon_spec (p := G _) (c.returnsBy w)
  let : Module ℚ≥0 (p₀.counter z).dir.desk.E :=
    inferInstanceAs (Module ℚ≥0 (p₀.counter z).E)
  obtain ⟨u, hu⟩ := h.light.daylight (s := σ) (e := e)
    (hg.mono fun _ h => Teller.Deposit.ReturnsBy.correspond h)
  exact ⟨σ, u, hu, hg⟩

variable [BookLaw] [Price.InitialAPI]

theorem recovered_light {z P' c} (h : r.Recovered p₀ z P' c) :
    r.Light p₀ z P' := by
  let : Module ℚ≥0 (p₀.counter z).dir.desk.E :=
    inferInstanceAs (Module ℚ≥0 (p₀.counter z).E)
  exact h.league.sunlight

theorem Encore.daybreak {z Y} (h : r.Encore p₀ z Y) :
    r.Daybreak p₀ z Y :=
  ⟨h, recovered_light (h.encore .finite).toRecovered⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
