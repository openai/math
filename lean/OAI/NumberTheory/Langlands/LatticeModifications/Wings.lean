module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inked
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid

/-!
# Passive lift of a seed coupon to a word

Given a list witnessing a price secant gain on the fastest chip in a slot,
fill out poses by passive meshes on each of the other chips independently.
Which offsets to use on passive chips can even depend on the input Pair.
The key is a length estimate by residue rank (the passive mesh theorem).

Interface here is for one slot at a time. Uses actual units including the
actual (not limiting) σ. Cardinality bound written as cost × factor.

See P4 `box:initial`. No replacement of passive chips by fixed ones across
the switches needed: price secant gains can be counted one Pair at a time
via quotienting.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open FieldSetup Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape}

namespace Station

variable {I : Type u}

/-- One fastest chip input: cost & gain.
`H` is the final price (also used as window width), `h` the initial.
`count` and `target` in units of nominal number and nominal rank respectively. -/
def InkInput [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    (r : Station I l y) (D : Vox R p C) (Q : Gears) (P : Reserve)
    (b : Badge) (i : I) {z : ℕ} (array : Finset ((r.v i).quake z).Pair)
    (h H count target : ℝ) : Prop :=
  let bits := P.bits b
  let s := (r.s i).side b.col
  let t := (r.s i).color b.col
  let m := r.micro i b
  let score := (r.s i).score b
  let L := Q.seedDensity S.clock t (r.x b) m
  let pack (a : ℝ) := array.sup fun y =>
      genTail H a (D.chip (r.x b) bits ((y.site s).songs t m) score)
  array.card ≤ count * L ∧
    target * (bits.quota m score * L) ≤ gap (pack H) (pack h)

end Station

namespace Fleet

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  (f : Fleet R p)

/-- Passive fill law. -/
def Wings (l : S.Scope p) : Prop :=
  let Q := f.gears S.chassis
  ∀ {I : Type u} {U : UFrame I} {y : ℕ → S.QuakeShape}
    {r : Station I l y} {A : Badges} (_ : r.Valid U A)
    {z : ℕ} (hz : A.slots = {z}) {ε : ℝ}, 0 < ε → ε < 1 →
  ∃ K > (0 : ℝ), ∀ n : ℕ,
  ∀ᶠ i in U.f,
  ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] (D : Vox R p C), f.has D →
  ∀ (P : Reserve) (b : Badge), b ∈ A →
    (∀ a ∈ A, a ≠ b → (r.x a).speed (r.micro i a) < (r.x b).speed (r.micro i b)) →
  ∀ (array : Finset ((r.v i).quake z).Pair), (∀ y ∈ array, y.Tier n) →
  ∀ {h H count target : ℝ}, 0 < H → h ≤ H →
    r.InkInput D Q P b i array h H count target →
  ∃ lots : Finset (r.poses A i),
    let unit := P.unit A Q (r.s i) r.x (r.micro i)
    let σ := (r.s i).sigma A
    (∀ X ∈ lots, r.Allows A n i X ∧ X.pair ⟨z,by simp [hz]⟩ ∈ array) ∧
    lots.card * r.quota P A i ≤ K * count * (unit * σ) ∧
    ∀ W ≥ H,
      let pack (a : ℝ) := lots.sup fun X => genTail W a (r.cut D P A i X)
      (1-ε) * target * (unit * σ) ≤ gap (pack H) (pack h)

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications
