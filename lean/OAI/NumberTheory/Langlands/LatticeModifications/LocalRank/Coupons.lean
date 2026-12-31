module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Range
public import OAI.NumberTheory.Langlands.LatticeModifications.Program
public import OAI.NumberTheory.Langlands.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid

/-!
# Finite gains on fixed boxes, uniformly at scalar evaluations

The lower-coupon predicate asks for one secant at a time, using one
array in all evaluations. Its target is at the actual density; at
the limiting density this is a lower bound on a pressure secant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open CategoryTheory.Langlands
open Filter FieldSetup

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y}
    {A : Badges} {b : Bouquet r}
    [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} (f : Fleet R p)

def scale (r : Station I l y) (A : Badges) (i : I) :=
  (⊤ : Reserve).unit A (f.gears S.chassis) (r.s i) r.x (r.micro i) * (r.s i).sigma A

lemma scale_pos (r : Station I l y) (A : Badges) (i : I) : 0 < scale f r A i :=
  mul_pos (Reserve.unit_pos ..) (Schedule.sigma_pos ..)

def pack {f : Fleet R p} {i : I} (e : f.Single)
    (s : Finset (r.poses A i)) (w h : ℝ) :=
  s.sup fun x => genTail w h (r.cut e.D ⊤ A i x)

structure Funding (b : Bouquet r) (u K : ℝ) {i : I}
    (s : Finset (r.poses A i)) : Prop where
  where_ (x) : x ∈ s → x ∈ b.domain A u true i
  cost : s.card * r.quota ⊤ A i ≤ K * scale f r A i

def Coupons (b : Bouquet r) (U : UFrame I) (A : Badges) (j : ℝ) : Prop :=
  ∀ {u}, 0 < u → ∀ {a h h'}, 0 < a → a < h → h < h' → h' < j →
  ∀ ν ∈ Set.Ioo 0 1, ∃ K, ∀ᶠ i in U.f,
    ∃ s : Finset (r.poses A i),
      Funding f b u K s ∧
      ∀ (e : f.Single), ∀ w ≥ u*h',
        (u * (h'-h)) * (ν * b.area A * simplexVol (b.z A) a) * scale f r A i ≤
        gap (pack e s w (u*h')) (pack e s w (u*h))

def AllCoupons (l : S.Scope p) (J : Thresholds S p) : Prop :=
  Nonempty f.Single →
  ∀ {y : ℕ → S.QuakeShape} {I : Type} {r : Station I l y} {U : UFrame I}
    {A : Badges} {b : Bouquet r}, r.Valid U A → A.Nonempty →
    b.Ready U A → b.Separated U A →
      ∀ {j}, b.Small U A J j → Coupons f b U A j

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
