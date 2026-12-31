module

public import OAI.NumberTheory.Langlands.LatticeModifications.SeedPaint
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.RawPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned

/-!
# On-air radial pricing in a detector's bank

P4 "The price of one coordinate". Law API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack
open Rates FieldSetup FieldSetup.Scope Real Filter _root_.Topology
set_option autoImplicit false

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {q : l.Quake} {s : Bool} {X : q.Loupe (fun _ => s)}
variable {K : LabelKit} {A : RateAtlas K} {G : EN.Geo K} {Q : Choir A G p}
    {m : Micro} {w : Stock m} {R : Reel S.clock} {k : Hire w R} {g : R.Groups}

/-- Native speed. -/
abbrev walk (S : FieldSetup F) (τ : S.clock.Color) (i : S.clock.Osc) :=
  S.clock.speed τ i.1

/-- One paying slot. -/
structure HireSlot (k : Hire w R) (j : R.Slot) (i : S.clock.Osc) (δ : ℝ) : Prop where
  variant : k.variant j = none
  summand : R.summand j.1 = S.clock.reads i.1
  recut : (k.recut j).val ∈ Set.Icc (-δ) δ
  finer : k.finer j = false

/-- Bank sees a site. -/
def Broadcasting (k : Hire w R) (g : R.Groups) (b : Option g.Color)
    (T : S.clock.Color) (Y : R.Film S.chassis p) (y : q.Site s) : Prop :=
  ∀ j : g.Part b, Y j.val = (y.songs T m (some (w.worker (k.leaf j)))) (k.row j)

/-- Customer stencil. loupe label is irrelevant; detector at y. -/
structure Customer (X : q.Loupe (fun _ => s)) (y : q.Site s) (m : Micro)
    (v : S.clock.Osc → ℝ) (u δ : ℝ) (x : q.Pair) (d : S.clock.Osc → ℝ) : Prop where
  offset : ∃ g ∈ S.chart.cube (4*m.paintSide), x.label = (y.offset g).label
  depth : d ∈ Set.Icc (u • v) (u • v + fun _ => u*δ)
  pitched : Pin.Pitched p d
  shell : x ∈ X.shell d
  exact : Pin.Target X x d

/-- At one bank, paired detector coverage and radial exactness. -/
def OnAir (t : Tuner) (Q : Choir A G p) (k : Hire w R) (g : R.Groups) (b : Option g.Color)
    (τ T : S.clock.Color) (v : S.clock.Osc → ℝ) (u ε α δ : ℝ) (X : q.Loupe (fun _ => s))
    (i : S.clock.Osc) (Y : R.Film S.chassis p) (y : q.Site s) : Prop :=
  let M := g.mass m b
  let H := k.raw t S.chassis
  let B := rawCap m
  ∃ (P : Radial G (H.bank A g b)), ∃ rate ∈ Set.Icc 0 (α*M / (walk S τ i * (1-ε))),
    (∀ (n : Net G (H.bank A g b)), Subsingleton n.Idx →
      (∀ j, n.ray j = H.echo Q g Y b ∧ n.loss j ≤ (1-ε)*(α*M)) →
      P.Fits n m B u (H.energy Q m g b)) ∧
    (∀ (Z : R.Film S.chassis p), Reel.Reasonable Z m.coarse →
      ∀ {x d}, Customer X y m v u δ x d → Broadcasting k g b T Z (x.site s) →
      P.Live m B u (H.echo Q g Z b) ∧
        |P.price m (H.echo Q g Z b) 1 - rate*d i| ≤ u/B^10)

/-- Local guarantee in a neighborhood of the final color. -/
def Radio (l : S.Scope p) (t : Tuner) (shape : S.QuakeShape) (s : Bool)
    (τ : S.clock.Color) (v : S.clock.Osc → ℝ) (ε α δ : ℝ) (U : Set S.clock.Color) (m : Micro) : Prop :=
  ∀ {K : LabelKit} {A : RateAtlas K} {G : EN.Geo K} {Q : Choir A G p}, Q.Valid →
  ∀ T ∈ U, ∀ {q : l.Quake}, q.shape = shape →
  ∀ {u : ℝ}, 0 < u → ∀ {w : Stock m} {R : Reel S.clock} {k : Hire w R} {g : R.Groups}
    {b : Option g.Color}, g.mass m b ∈ Set.Icc (1/rawCap m) (rawCap m) →
  ∀ {i}, (∀ j : g.Part b, HireSlot k j i δ) →
  ∀ {X : q.Loupe (fun _ => s)} {y : q.Site s}, y.string = X.center.string s →
  ∀ {Y}, Reel.Reasonable Y m.coarse → Broadcasting k g b T Y y →
    (∀ j : g.Part b, (Y j.val).Bounded (exp (m.lg^2))) →
    OnAir t Q k g b τ T v u ε α δ X i Y y

/-- Law of local hiring in the raw regime. -/
def Law (l : S.Scope p) (t : Tuner) : Prop :=
  ∀ {shape : S.QuakeShape}, shape.Ordinary →
  ∀ {s τ}, Ordered p shape s τ →
  ∀ {V}, S.clock.Native p (shape.order s) V →
    (∀ i, V (.inl i) = S.clock.speed τ (.inl i)) →
  ∀ {ε}, ε ∈ Set.Ioo (0:ℝ) 1 →
    ∃ α ∈ Set.Ioo 0 ε, ∃ δ ∈ Set.Ioo 0 ε, ∃ U ∈ 𝓝 τ,
      ∀ᶠ m in comap Micro.M atTop, Radio l t shape s τ (S.clock.spreadAxes V) ε α δ U m

end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
