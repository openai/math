module

public import OAI.NumberTheory.Langlands.LatticeModifications.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Wings
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Inquill

/-!
# Ordinary lower coupon with a common witness list
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open CategoryTheory.Langlands
open Filter FieldSetup
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} (f : Fleet R p)

abbrev full : TrimBits := ⟨true,⊤⟩

def CommonCoupon (l : S.Scope p) : Prop :=
  Nonempty f.Single →
  ∀ (y : S.QuakeShape), y.Ordinary → ∀ (s : Bool)
    {T : Set S.clock.Color}, IsCompact T → (∀ t ∈ T, Ordered p y s t) →
  ∀ g > (0 : ℝ), ∀ C : ℝ, ∀ n : ℕ,
  ∃ H ∈ 𝓝 (1 : Offset S.n F), ∀ {τ : Type} [Fintype τ],
  ∃ j > (0 : ℝ), ∀ x : Chip,
  ∀ v, S.clock.Drop p (ClockData.Earlier (y.order s)) g v → (∀ i, v i ≤ C) →
  ∀ {a b c ε : ℝ}, 0 < a → a < b → b < c → c < j * x.width → 0 < ε →
  ∃ budget > (0 : ℝ),
  ∀ (mask : τ → Jordan (Offset.Haar S.n F S.b)),
  ∀ V ∈ 𝓝 (1 : Offset S.n F), ∀ B : ℝ,
  ∀ᶠ m in comap Micro.M atTop, ∀ {q : l.Quake}, q.shape = y →
  ∀ (P : τ → SeedPatch q s), (∀ i, (P i).mask = mask i) →
    (∀ i, (P i).Snug n n H) →
    Pairwise (fun i j => (P i).Apart (P j) V) →
  ∀ t ∈ T, ∀ score : ℝ, |score| ≤ B → ∀ u > 0,
  ∃ array : Finset q.Pair,
    let area := ∑ i, (P i).area
    let d := (f.gears S.chassis).seedDensity S.clock t x m
    (∀ y ∈ array, ∃ i, y ∈ (P i).room u v) ∧
    array.card ≤ budget * (area * d) ∧
    ∀ e : f.Single,
      let pack (h : ℝ) := array.sup fun y =>
        genTail (u*c) (u*h) (e.D.chip x full ((y.site s).songs t m) score)
      (1-ε) * (u * (c-b)) * (full.quota m score * d * simplexVol v a * area)
        ≤ gap (pack c) (pack b)

def CommonWings (l : S.Scope p) : Prop :=
  let Q := f.gears S.chassis
  Nonempty f.Single →
  ∀ {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape}
    {r : Station I l y} {A : Badges}, r.Valid U A →
  ∀ {z : ℕ} (hz : A.slots = {z}) {ε : ℝ}, 0 < ε → ε < 1 →
  ∃ K > (0 : ℝ), ∀ n : ℕ,
  ∀ᶠ i in U.f, ∀ (b : Badge), b ∈ A →
    (∀ a ∈ A, a ≠ b → (r.x a).speed (r.micro i a) < (r.x b).speed (r.micro i b)) →
  ∀ (array : Finset ((r.v i).quake z).Pair), (∀ y ∈ array, y.Tier n) →
  ∀ {h H count target : ℝ}, 0 < H → h ≤ H →
    (∀ e : f.Single, r.InkInput e.D Q ⊤ b i array h H count target) →
  ∃ lots : Finset (r.poses A i),
    let scale := (⊤ : Reserve).unit A Q (r.s i) r.x (r.micro i) * (r.s i).sigma A
    (∀ X ∈ lots, r.Allows A n i X ∧ X.pair ⟨z,by simp [hz]⟩ ∈ array ∧ X.offset b = 1) ∧
    lots.card * r.quota ⊤ A i ≤ K * count * scale ∧
    ∀ (e : f.Single), ∀ W ≥ H,
      let pack (a : ℝ) := lots.sup fun X => genTail W a (r.cut e.D ⊤ A i X)
      (1-ε) * target * scale ≤ gap (pack H) (pack h)

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
