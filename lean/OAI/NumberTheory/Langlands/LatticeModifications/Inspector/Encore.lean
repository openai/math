module
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Extract
public import OAI.NumberTheory.Langlands.LatticeModifications.Bid.Yearbook.Bid
public import OAI.NumberTheory.Langlands.LatticeModifications.Account

/-!
# Echo API

Main point: `EchoAPI.encore`, comparing a year test to a strict one
built by adjoining a vacancy. Gives point wages and a saturation
criterion. Includes extracting at Seat, e.g., for use with
simultaneous records or for joint comparisons.

See Receipt for the criteria on loose tests; Closure to issue.
Proof modules: Metrics, Year, Cost, Activation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Filigree
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  (T : Theatre h U y) {W : WireSys B.N} {g : Rise l Unit}

open Pad

abbrev duo (A D : I → Tokens) : I → Tokens := fun i => A i ∪ D i
abbrev hear (e : W.Emb m.outpost.sys) (K : EchoScore S I W) :
    EchoScore S I m.outpost.sys := fun i w => e.app (K i w)

/-- Extract on the loose side from the strict input. Takes only
deck, selections and foundry (and works in the input system). -/
def elicit (b : Foundry B S) (d : Deck U) (A D : I → Tokens)
    (Y : EchoScore S I W) : EchoScore S I W :=
  fun i w => b.extractCash w (glyph d D i) (Y i (glyph d (duo A D) i))

namespace Theatre

abbrev space (A : I → Tokens) (X X' : EchoScore S I W) (i) :=
  rdist (T.atGlyph A X i) (T.atGlyph A X' i) / T.t.unit B.gears (glyph T.d A i)
abbrev Near (A : I → Tokens) (X X' : EchoScore S I W) :=
  Tendsto (T.space A X X') U.f (𝓝 0)

variable (A D : I → Tokens) (n : I → Marker)

/-- Criterion to compare X at the loose test with Y at the strict test.
Both raw comparisons are inside a common lattice for each year.
For switching to yearbook words see `InTune.word`. -/
def InTune (X Y : EchoScore S I W) : Prop :=
  Tendsto (fun i =>
    rdist (b.pad (glyph T.d D i) (T.atGlyph A X i))
      (b.cash (glyph T.d A i) (glyph T.d D i) (T.atGlyph (duo A D) Y i)) /
    T.sta.unit n i) U.f (𝓝 0)

structure Pitch : Prop where
  word (E : I → Tokens) : ∀ᶠ i in U.f, wordAt (T.r i) (E i) = glyph T.d E i
  join {W : WireSys B.N} {α : Type} (s : Finset α) (X Y : α → EchoScore S I W) :
    (∀ j ∈ s, T.InTune A D n (X j) (Y j)) →
    T.InTune A D n (s.sup X) (s.sup Y)
  bound {W : WireSys B.N} (_ : W.Emb m.outpost.sys)
      {X Y X' Y' : EchoScore S I W} :
    T.InTune A D n X Y → T.InTune A D n X' Y' →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f,
      T.space A X X' i ≤ T.space (duo A D) Y Y' i + ε

/-- Achievement, with comparison criterion and extraction through Seat.
For stamps we give the extraction meaning after mapping, up to Near
(year regime rank error); not claiming WaxYears itself stable under
such an error. -/
structure Encore (a : District g) (rate z : ℚ)
    (Y : T.Scores) : Prop where
  engages (r) : Well (o := m.outpost) a r →
    Engagement (o := m.outpost) T.d T.t T.f T.j rate z (glyph T.d A) r
  exists_sated : ∃ X, T.Sated a z A X
  earns (X) : T.Sated a z A X → T.EchoEarned a z A X
  tune {W : WireSys B.N} (e : W.Emb m.outpost.sys)
      (X V : EchoScore S I W) :
    T.Near (duo A D) (hear e V) Y →
    (T.InTune A D n X V ↔ T.Sated a z A (hear e X))

  extract {W : WireSys B.N} [W.Attained] (e : W.Emb m.outpost.sys)
      (V : EchoScore S I W) :
    T.Near (duo A D) (hear e V) Y →
    T.Sated a z A (hear e (elicit b T.d A D V))
  stamp {W : WireSys B.N} [W.Attained] (e : W.Emb m.outpost.sys)
      (v : EchoScore S I W) (r : Sprig g) :
    Well (o := m.outpost) a r → T.Waxy z (duo A D) r (hear e v) →
    T.InTune A D n (elicit b T.d A D v) v ∧
      ∀ k, T.Waxy z A r k → T.Near A (hear e (elicit b T.d A D v)) k

end Theatre

abbrev Theatre.annals : Bid.Yearbook s I :=
  ⟨m.outpost.sys, h.tailor, h.plate.views (fun _ => T.W), T.r⟩

structure EchoAPI (L : Daylight S) (c : Census) (h : m.Warranty s l H) : Prop where
  access {I : Type} {U : UFrame I} {y} {T : Theatre h U y} :
    T.SetUp → T.annals.Access U T.f
  medal {I : Type} {U : UFrame I} {y} {T : Theatre h U y} :
    T.SetUp → ∀ {x A n}, Broad T.sta x A n → T.Medal x A n
  pitch {I : Type} {U : UFrame I} {y} {T : Theatre h U y} :
    T.SetUp → ∀ {x A D n}, Pad.Frame T.sta x A D n → T.Pitch A D n

  encore {I : Type} {U : UFrame I} {y} {T : Theatre h U y}
      {g : Rise l Unit} {a : District g} {K} {o : Ribbon m.outpost S} :
    T.SetUp →
    Campaign a L (c.emblem l) T.d T.venue T.F' T.f T.j K →
    a.Paid T.d T.venue T.f T.j K (fun _ => o) →
    ∀ {x A D n}, Pad.Frame T.sta x A D n →
    ∀ {q z}, q ∈ Set.Ioo 0 (a.rate K) → XP.Live T.f q x z → 0 < z →
    T.Encore A D n a (a.rate K) z (fun _ => o z)

namespace Theatre
variable {T} {A D : I → Tokens} {n : I → Marker}

omit [QLinear B.N]

omit [Serre.Available] in
lemma InTune.word (p : T.Pitch A D n) {X Y : EchoScore S I W} (k : T.InTune A D n X Y) :
    Tendsto (fun i =>
      let w (E : I → Tokens) := wordAt (T.r i) (E i)
      rdist (b.pad (w D) (X i (w A)))
        (b.cash (w A) (w D) (Y i (w (duo A D)))) / T.sta.unit n i) U.f (𝓝 0) := by
  apply Tendsto.congr' _ k
  filter_upwards [p.word A, p.word D, p.word (duo A D)] with i h1 h2 h3
  have e := congr (congr (congrArg (fun v d w =>
    rdist (b.pad d (X i v)) (b.cash v d (Y i w)) / T.sta.unit n i)
    h1.symm) h2.symm) h3.symm
  exact e

lemma Encore.tuned {a : District g} {rate z : ℚ} {Y : T.Scores}
    (e : T.Encore A D n a rate z Y) (X) :
    T.InTune A D n X Y ↔ T.Sated a z A X := by
  refine e.tune (.id _) X Y ?_
  change T.Near (duo A D) Y Y
  unfold Near space
  simp

end Theatre
end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
