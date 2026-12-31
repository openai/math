module

public import OAI.NumberTheory.Langlands.LatticeModifications.Brisk
public import OAI.NumberTheory.Langlands.LatticeModifications.Cold
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid

/-!
# Native coupons with an external mask

Reserve (station) plus arbitrary extra factor yielding payments in
a slope simplex shell. P4: shallow native coupons for point equations.
-/

@[expose] public section
noncomputable section

universe w

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open FieldSetup Filter Rates

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

def Micro.paintSide (m : Micro) : ℝ := Real.exp (-(m.lg ^ (6.09 : ℝ)))

/-- Bank reserved for Cold pricing. -/
def Micro.paintBank (m : Micro) (h : 1 < m.trunc) : Finset m.Leaf :=
  {some (⟨1,h⟩, true), some (⟨1,h⟩, false)}

namespace SeedPatch

variable {q : l.Quake} {s : Bool} (P : SeedPatch q s)

/-- Sample at exact depths, archimedean offset. Absolute depths. -/
structure Stamp (u : ℝ) (v : S.clock.Osc → ℝ) (δ : ℝ) (y : q.Pair)
    (g : Offset S.n F) (d : S.clock.Osc → ℝ) : Prop where
  mem : g ∈ P.mask
  addr : y.label = P.root.addr g
  depth : d ∈ Set.Icc (u • v) (u • v + fun _ => u*δ)
  pitched : Pin.Pitched p d
  shell : y ∈ P.root.shell d
  exact : Pin.Target P.root y d

end SeedPatch

namespace Station

variable {I : Type w} {y : ℕ → S.QuakeShape} (r : Station I l y)
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [SemTensor C]
variable {A : Badges} {s : Bool} {τ : Type}

open Classical in
/-- Price hypothesis on the extra factor (masked).
Pricing the target occupancy and against competitors very near.
The slope diversion `g` can even be decided separately at each target. -/
def Paint {i : I} (z : A.slots) (P : τ → SeedPatch ((r.v i).quake z) s)
    (m : Micro) (v : S.clock.Osc → ℝ) (u a c δ : ℝ) (loss : τ → ℝ)
    {X : C} (extra : r.poses A i → Sb X) (earned : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (_ : Fintype.card ι ≤ Real.exp (m.lg ^ 20))
    (x : ι → r.poses A i) (j : ι → τ) (G : ι → Offset S.n F)
    (d : ι → S.clock.Osc → ℝ),
    (∀ t, (x t).Inside r.x (r.micro i) A) →
    (∀ t, (P (j t)).Stamp u v δ ((x t).pair z) (G t) (d t)) →
    ∀ (t : ι), ∀ k ∈ simplex v a, loss (j t) ≤ v ⬝ᵥ k →
    ∃ g ∈ Set.Icc 0 k,
      Pays (u*c) (extra ∘ x) earned
        (fun w => if j w = j t ∧ (G t)⁻¹ * G w ∈ S.chart.cube m.paintSide
          then g ⬝ᵥ d w - 2 * m.coldFee u else 0)
        (fun w => if w = t then g ⬝ᵥ d w + 2 * m.coldFee u else u*c)
        (earned * m.coldTol u)

variable [LengthComplete C] [Fintype τ] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K}

/-- Ink coupon on the extruded layout.
Output tensors are extra first, then reserve station. -/
def Painted (D : Vox R p C) (Q : Gears) (W : Reserve)
    {i : I} (z : A.slots) (P : τ → SeedPatch ((r.v i).quake z) s)
    (v : S.clock.Osc → ℝ) (u a b c ε budget : ℝ) (loss : τ → ℝ)
    {X : C} (extra : r.poses A i → Sb X) (earned : ℝ) : Prop :=
  let scale := W.unit A Q (r.s i) r.x (r.micro i) * (r.s i).sigma A
  let vol := ∑ t, (P t).area * (simplexVol v a - simplexVol v (loss t))
  ∃ lots : Finset (r.poses A i),
    (∀ x ∈ lots, x.Inside r.x (r.micro i) A ∧ ∃ t, x.pair z ∈ (P t).room u v) ∧
    lots.card * r.quota W A i ≤ budget * scale ∧
    let pack (h : ℝ) := lots.sup fun x =>
      (extra x).tensor (genTail (u*c) (u*h) (r.cut D W A i x))
    (1-ε) * (u * (c-b)) * vol * (earned * scale) ≤ gap (pack c) (pack b)

end Station

namespace Fleet

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} (f : Fleet R p)

/-- Extruded Ink coupon at capacity proportional to a wide chip.
That chip is charged for foreign tiles (`Cold`) and for residual
nonnegative radial slopes.

Station has one slot `z`; `b₀` and `wide` may even coincide.
No neighborhood restriction on the offset patches here except
through `Cold`; use canonical cube on wide chip; `Snug .. Set.univ` bounds the two tiers. -/
def Painter (l : S.Scope p) : Prop :=
  ∀ (shape : S.QuakeShape), shape.Ordinary →
  ∀ s, ∀ v ∈ shape.cone (fun _ => s) p,
  ∀ {T : Set S.clock.Color}, IsCompact T → (∀ t ∈ T, Ordered p shape s t) →
  ∃ j > (0 : ℝ),
  ∀ {I : Type w} {U : UFrame I} {y : ℕ → S.QuakeShape}
    {r : Station I l y} {A : Badges} (_ : r.Valid U A)
    (z : A.slots), A.slots = {z.val} → y z = shape →
  ∀ b₀ ∈ A, ∀ wide ∈ A, (r.x wide).radius = none →
  ∀ {a b c ε δ : ℝ}, 0 < a → a < b → b < c →
    c < j * (r.x wide).width → 0 < ε → ε < 1 → 0 < δ →
  ∀ (n : ℕ) {τ : Type} [Fintype τ] (mask : τ → Jordan (Offset.Haar S.n F S.b))
    (loss : τ → ℝ), (∀ t, loss t ≤ a) →
  ∃ budget > (0 : ℝ),
  ∀ᶠ i in U.f,
    let m := r.micro i wide
    (∀ a ∈ A, a ≠ b₀ → (r.x a).speed (r.micro i a) < (r.x b₀).speed (r.micro i b₀)) →
    (r.s i).side b₀.col = s → (r.s i).side wide.col = s →
    (r.s i).color wide.col ∈ T → r.micro i b₀ = m →
    ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] (D : Vox R p C), f.has D →
    ∀ (W : Reserve), W wide 0 → W wide 1 →
    ∀ (P : τ → SeedPatch ((r.v i).quake z) s), (∀ t, (P t).mask = mask t) →
      (∀ t, (P t).Snug n n Set.univ) →
    ∀ u > 0,
      (∀ hb, D.Cold (r.x wide) m (m.paintBank hb) P ((r.s i).color wide.col) u v (u*c)) →
    ∀ {X : C} (extra : r.poses A i → Sb X) {earned}, 0 < earned →
      r.Paint z P m v u a c δ loss extra earned →
      r.Painted D (f.gears S.chassis) W z P v u a b c ε budget loss extra earned

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications
