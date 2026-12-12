module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Basic
public import OAI.NumberTheory.Transcendence.TensorRate.Width

/-!
# Bounds on prices for products of shared labels

All logarithms are in base two.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open MeasureTheory Filter Topology
open scoped Classical

variable (K E : Type) [RCLike K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E]

/-! ## Semantics, rules of calculation and testing -/

/-- Product of binary wires. -/
def Probes {S : Type} (b : Bundle S) : Prop :=
  ∀ j, Nat.card (b.A j) = 2 ∧ Nat.card (b.P j) = 2 ∧ Function.Injective (b.loc j)

structure Calculus : Prop where
  not_nf : ¬ NumberField K

  -- Spatial systems and supremum
  lift (p : Spatial ℚ E) : ∃ r : Spatial K E,
    ∀ x, r.1 (Obj.base (algebraMap ℚ K) x) = p.1 x
  exists_spatial : AdmitsRationalPrice E → Nonempty (Spatial K E)
  compact : CompactSpace (Spatial K E)
  le_P (r : Spatial K E) (x) : r.1 x ≤ P x
  attains (r : Nonempty (Spatial K E)) (x) : ∃ p : Spatial K E, p.1 x = P x
  ideal (p : Spatial K E) (b : Bundle E) :
    p.1 (tensorObj b.layout (b.Y K)) = b.charge W

  -- Testing prices on a finite set: `pull` is restriction, no loss
  extend (s : Finset E) (hs : s.Nonempty) (p : Price K s) :
    ∃ q : Price K E, q.pull ((↑) : s → E) = p

  -- Cost in distortion-one units ↔ width-one units
  units (s : Finset E) (x : Obj K E) (c) :
    Cost W s x c ↔ ∀ p, wid p s = 1 → Fits p x (distortion W s p * c)
  distortion_test (s : Finset E) (p : Price K E) (h : wid p s = 1) :
    0 < distortion W s p ∧
      (∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ distortion W s p * dist a b) ∧
      (∃ u ⊆ s, 2 ≤ u.card ∧ distortion W s p = wid p u / W u)
  cost_mul (s : Finset E) (x y : Obj K E) (c d) :
    Cost W s x c → Cost W s y d → Cost W s (x*y) (c+d)
  cost_res (s : Finset E) (x y : Obj K E) (c) :
    Cost W s x c → x.Res y → Cost W s y c
  cost_sum (s u : Finset E) (hs : u ⊆ s)
      {I X : Type} [Fintype I] [Finite X]
      (L : Layout E X) (hL : L.supp ⊆ u) (x : I → X → K) (c) :
    (∀ i, Cost W s (tensorObj L (x i)) c) →
    Cost W s (tensorObj L (∑ i, x i)) (c + W u * bits I)

  -- Uniform = testing at nonexpansive placements in complete spaces
  uniform_iff (s : Finset E) (x : Obj K E) (c) :
    Uniform s x c ↔
      ∀ (T : Type) [MetricSpace T] [CompleteSpace T] (p : Spatial K T)
        (f : E → T), (∀ a ∈ s, ∀ b ∈ s, dist (f a) (f b) ≤ dist a b) →
        Fits p.1 (Obj.map f x) c
  lipschitz (s : Finset E) (x : Obj K E) (c r : ℝ) (hr : 0 < r)
      (h : Uniform s x c) (p : Price K E)
      (hLip : ∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ r * dist a b) :
    Fits p x (r*c)
  uniform_cost (s u : Finset E) (hs : s ⊆ u) (x : Obj K E) (c) :
    Uniform s x c → Cost W u x c
  contract (u : Finset E) {I : Type} [Fintype I]
      (s : I → Finset E) (x : I → Obj K E) (c : I → ℝ)
      (h : ∀ i, Uniform (s i) (x i) (c i)) (y : Obj K E)
      (hy : y.supp ⊆ u) (build : (∏ i, x i).Res y) :
    Uniform u y (∑ i, c i)

  -- Lemma 8.2, including simultaneous probes
  probes (s : Finset E) {I : Type} [Fintype I]
      (x : I → Obj K E) (c : I → ℝ)
      (h : ∀ i, x i ≠ 0 → ∀ p : Spatial K E, p.1 (x i) < c i) :
    ∃ u, s ⊆ u ∧ ∃ b : Bundle E, Probes b ∧ b.On u ∧
      ∀ p : Price K E, ShortOn u p → ∀ i, x i ≠ 0 →
        p (x i) + p (tensorObj b.layout (b.Y K)) ≤ c i + b.charge W

class Basics : Prop where
  all (K E : Type) [RCLike K] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E] : Calculus K E

/-! ## High precision -/

/-- 6.2 (modular preorder and its pricing form). The fixed per-slot selector
size is 2^k (k = 0 for absolute-only case of 6.2).
As in High, precision is policed by arbitrary integer multiples
of n. The upper-limsup bound on denominator precisionCost means eventually
at most (k + ε)n for each ε > 0. Here even frequent witnesses
(meeting the estimates together) suffice. -/
class Lifting : Prop where
  lift (K S X Y : Type) [RCLike K] [Fintype S] [Nontrivial S]
      [Fintype X] [Fintype Y]
      (L : Layout S X) (M : Layout S Y)
      (t : X → ℤ) (x : Y → ℤ) (ht : t ≠ 0) (hx : ∃ i, |x i| = 1)
      (m : Mode) (hm : Valid m) (k : ℕ)
      (h : ∀ (q : ℕ) (ε : ℝ), 0 < ε → ∀ n₀ : ℕ, ∃ n ≥ n₀, ∃ h : ℕ,
        precisionCost m h ≤ (k + ε) * n ∧
        ∃ a : (Fin n → X) → K, Near m (q*n) h (tpow (fun i => (t i : K)) n) a ∧
          ∀ p : Price K S, p.width id = 1 →
            p.ρ (tensorObj (L.pow n) a) ≤ p.ρ (tensorObj M (fun i => (x i : K))) ^ n) :
    let u := tensorObj L (fun i => (t i : ℚ))
    let v := tensorObj M (fun i => (x i : ℚ))
    AsymptoticOrder {u} {v * (Raw.label ℚ id (Fin (2^k))).obj} ∧
    (k = 0 → AsymptoticOrder {u} {v}) ∧
    ∀ p : Price ℚ S, p u ≤ p v + k * p.width id

/-- 6.1 with finite thresholds. -/
class High : Prop where
  bound (K E : Type) [RCLike K] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E]
      (flat : AdmitsRationalPrice E) (m : Mode) (hm : Valid m)
      (s : Finset E) (R ε : ℝ) (hε : 0 < ε) :
    ∃ Q n₀ : ℕ, ∀ n ≥ n₀, ∀ (b : Bundle E), b.On s → b.load ≤ R * n →
      ∀ (x : b.Index → K) (h : ℕ), Near m (Q*n) h (b.Y K) x →
        ∀ (c : ℝ), 0 ≤ c → Cost W s (tensorObj b.layout x) c →
          b.charge W ≤ c + W s * precisionCost m h + ε * n

def depth (n : ℕ) := n^2 * (2^n - 1)

def ramp (d n : ℕ) (z : Fin (2^n) × Fin (2^n)) : K :=
  ((d : K)^(n^2)) ^ ((z.1.val : ℤ) - z.2.val)

/-- Line 1365. -/
class Example : Prop where
  matrix (K : Type) [RCLike K] (d : ℕ) (hd : Valid (some d)) (n : ℕ) :
    let J := Fin (2^n)
    let A := ramp K d n
    (∀ i : J, A (i,i) = 1) ∧
    (∀ i j : J, j < i → Grid d (↑(n^2 : ℕ)) (A (i,j))) ∧
    (∀ i j : J, i < j →
      ‖A (i,j)‖ ≤ ((d : ℝ)^(n^2))⁻¹ ∧ Grid d (-(depth n : ℤ)) (A (i,j))) ∧
    (∃ f g : J → K, A = tmul f g) ∧
    (∀ (S : Type) (p : Price K S) (a b), p (tensorObj (Layout.wire a b J) A) = 0) ∧
    IsLeast {h | Near (some d) (n^2) h (wire J K) A} (depth n)
  asymptotic (d : ℕ) :
    Tendsto (fun n : ℕ => precisionCost (some d) (depth n) / n) atTop (𝓝 1)

/-- Backing for equivalent precision normalizations. -/
class UnitsLaw : Prop where
  forward (K : Type) [RCLike K] (d : ℕ) (hd : Valid (some d))
      (q h : ℕ) (r : ℝ) (hqr : q ≤ r) (x e : K)
      (he : ‖e‖ ≤ (d:ℝ)^(-r))
      (hs : Grid d (-(h:ℤ)) e) (hl : Grid d (⌈r⌉₊ : ℤ) (x-e)) :
    Noise (some d) q h x
  back (K : Type) [RCLike K] (d : ℕ) (hd : Valid (some d))
      (q h : ℕ) (x : K) (hx : Noise (some d) (d*q) h x) :
    ∃ e : K, ‖e‖ ≤ ((d:ℝ)^q)⁻¹ ∧ Grid d (-(h:ℤ)) e ∧ Grid d q (x-e)

/-! ## Movements -/

abbrev legs {I S : Type} (D : I → Type) (a : I → S) :=
  Layout.pi fun i => Layout.atom (a i) (D i)

/-- Interpolation operator: combine inputs indexed by Ω. -/
def mix {K X Y Ω : Type} [Field K] (f : Y → Ω → X → ℤ)
    (x : Ω → X → K) (y : Y) : K :=
  ∑ᶠ e, ∑ᶠ i, (f y e i : K) * x e i

def mass {X Ω : Type} (v : Ω → X → ℤ) : ℝ :=
  ∑ᶠ e, ∑ᶠ i, ‖v e i‖

def Returned {S : Type} (s : Finset S) (r : ℝ) (b : Bundle S) : Prop :=
  b.On s ∧ (∀ j, Function.Injective (b.loc j)) ∧ b.load ≤ r

/-- Copying a label. -/
def copied {X J K : Type} [Zero K] (j : X → J) (x : X → K) (u : X × J) : K :=
  if u.2 = j u.1 then x u.1 else 0

/-- A zero-one operation extending copying with catalyst,
also defined on inconsistent inputs. -/
def masked {X J K B : Type} [Zero K] (m : (X × J) × B → Bool) (x : X → K) :
    (X × J) × B → K :=
  fun u => if m u then x u.1.1 else 0

structure Moves : Prop where
  -- Interpolate the marked legs; any unmarked legs may stand still (a i = b i).
  -- Take Ω indexing the choices in the support of the desired joint law.
  interpolate (s : Finset E) (I : Type) [Fintype I]
      (R ε : ℝ) (hε : 0 < ε) :
    ∃ C n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (D : I → Type) [∀ i, Fintype (D i)], (∑ i, bits (D i)) ≤ R * n →
    ∀ (Ω : Type) [Fintype Ω] (choice : Ω → I → Bool)
      (μ c : Ω → ℝ), (∀ e, 0 ≤ μ e) → (∑ e, μ e) = 1 →
    ∀ a b : I → E,
    let t i := ∑ e, if choice e i then μ e else 0
    let z i := (1 - t i) • a i + t i • b i
    let loc e i := if choice e i then b i else a i
    let X := ∀ i, D i
    (∀ i, a i ∈ s ∧ b i ∈ s ∧ z i ∈ s) →
    ∃ r : Bundle E, Returned s (C * n) r ∧
    ∃ f : X × r.Index → Ω → X → ℤ,
      (∀ y, mass (f y) ≤ 2 ^ (C*n)) ∧
      (∀ x, mix f (fun _ => x) = tmul x (r.Y K)) ∧
      -- means input cost bounds c give the averaged output net cost bound;
      -- we give per-price estimates and even allow a common offset
      ∀ (p : Price K E), distortion W s p = 1 →
      ∀ (x : Ω → X → K) (u : ℝ),
        (∀ e, Fits p (tensorObj (legs D (loc e)) (x e)) (c e + u)) →
        Fits p (tensorObj ((legs D z).prod r.layout) (mix f x))
          ((∑ e, μ e * c e) + u + ε * n + r.charge W)

  -- Copy to y. The reading property on the input support is pairwise.
  clone (s : Finset E) (R ε : ℝ) (hε : 0 < ε) :
    ∃ C n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (a : Finset E), a.Nonempty → a ⊆ s → ∀ y ∈ s,
    ∀ (X J : Type) [Fintype X] [Fintype J] [Nonempty J],
    bits X ≤ R * n →
    ∀ (L : Layout E X), L.supp ⊆ s → ∀ (x : X → K) (j : X → J),
    (∀ i ∈ a, ∀ u v, x u ≠ 0 → x v ≠ 0 → L.rel i u v → j u = j v) →
    ∃ r : Bundle E, Returned s (C * n) r ∧
    ∃ m : (X × J) × r.Index → Bool,
      masked m x = tmul (copied j x) (r.Y K) ∧
      (∀ u, m u = true → u.1.2 ∈ Set.range j) ∧
      ∀ (x' : X → K) (c : ℝ), Cost W s (tensorObj L x') c →
        Cost W s (tensorObj ((L.prod (Layout.atom y J)).prod r.layout) (masked m x'))
          (c + (W (insert y a) - W a) * bits J + ε * n + r.charge W)

class Tools : Prop where
  moves (K E : Type) [RCLike K] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E] : Moves K E
  near {K X Y Ω : Type} [RCLike K] [Fintype X] [Fintype Ω]
      (m : Mode) (hm : Valid m)
      (f : Y → Ω → X → ℤ) (cost : ℕ) (hc : ∀ y, mass (f y) ≤ 2^cost)
      (x x' : Ω → X → K) (q h : ℕ)
      (hx : ∀ e, Near m (q+cost) h (x e) (x' e)) :
    Near m q h (mix f x) (mix f x')

/-! ## Boundary estimate -/

open scoped RealInnerProductSpace

/-- Normalized angular measure (on vectors, carried by the unit sphere). -/
structure Angular (μ : Measure E) : Prop where
  finite : IsFiniteMeasure μ
  unit : ∀ᵐ g ∂μ, ‖g‖ = 1
  regular (i : E) : i ≠ 0 → ∀ᵐ g ∂μ, ⟪i, g⟫ ≠ 0
  invariant (f : E ≃ₗᵢ[ℝ] E) : μ.map f = μ
  width (s : Finset E) (h : s.Nonempty) :
    ∫ g, s.sup' h (fun x => ⟪x, g⟫) ∂μ = W s

class AngularLaw : Prop where
  exists_measure (E : Type) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E] :
    ∃ μ, Angular E μ

/-- Sphere directions away from a finite family of walls,
specified by nonzero normals. -/
def directions (walls : Finset E) : Set E :=
  {g | ‖g‖ = 1 ∧ ∀ w ∈ walls, ⟪w, g⟫ ≠ 0}

structure Boundary (μ : Measure E) : Prop where
  -- Bundle example; each projection onto chosen input words is bijective.
  pivot (b : Bundle E) :
    ∃ pivot : E → ∀ j, b.P j, ∀ g j i, ⟪b.loc j i, g⟫ ≤ ⟪b.loc j (pivot g j), g⟫
  demo (b : Bundle E) (pivot : E → ∀ j, b.P j)
      (h : ∀ g, ‖g‖ = 1 → ∀ j i, ⟪b.loc j i, g⟫ ≤ ⟪b.loc j (pivot g j), g⟫) :
    let f := fun g => ∑ j, bits (b.A j) * ⟪b.loc j (pivot g j), g⟫
    (∀ g, Function.Bijective (fun x : Function.support (b.Y K) =>
      fun j => x.1 j (pivot g j))) ∧ Integrable f μ ∧ (∫ g, f g ∂μ) = b.charge W

  -- Lemma 7.1: uniform thresholds; walls can vary too.
  bound (flat : AdmitsRationalPrice E) (s : Finset E) (m : Mode) (hm : Valid m)
      (R ε : ℝ) (hε : 0 < ε) :
    ∃ (δ : ℝ) (_ : 0 < δ) (Q n₀ : ℕ), ∀ n ≥ n₀,
    ∀ (I : Type) [Fintype I] (D : I → Type)
      [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)],
      (∑ i, bits (D i)) ≤ R * n →
    ∀ (x : I → E), (∀ i, x i ∈ s) →
    ∀ (b b' : (∀ i, D i) → K),
      b ≠ 0 → (∀ j, b j = 0 ∨ b j = 1 ∨ b j = -1) →
    ∀ (walls : Finset E) (inc : E → Finset I),
      0 ∉ walls →
      (∀ g ∈ directions E walls, ∀ᶠ v in 𝓝[directions E walls] g, inc v = inc g) →
      (∀ g ∈ directions E walls, Function.Bijective
        (fun j : Function.support b => fun i : inc g => j.1 i)) →
    ∀ (h : ℕ), precisionCost m h ≤ δ * n → Near m (Q*n) h b b' →
    ∀ (c : ℝ), 0 ≤ c → Uniform s (tensorObj (legs D x) b') c →
      let f := fun g => ∑ i ∈ inc g, bits (D i) * ⟪x i, g⟫
      Integrable f μ ∧ (∫ g, f g ∂μ) ≤ c + ε * n

class Flux : Prop where
  boundary (K E : Type) [RCLike K] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) (h : Angular E μ) : Boundary K E μ

/-! ## Fixed accuracy -/

variable {K E}

def gather (b : Bundle E) (o : E) : ℝ :=
  ∑ j, bits (b.A j) * ∑ i, dist (b.loc j i) o

def excess (b : Bundle E) (x : b.Index → K) : ℝ :=
  max 0 (P (tensorObj b.layout x) - b.charge W)

variable (K E)

/-- 8.1 and the trace estimate. -/
structure Sharp : Prop where
  bound (s : Finset E) (b : Bundle E) (hb : b.On s)
      (Z L G : b.Index → K) (α β : ℝ) (h : Split (b.Y K) Z L G α β) :
    Z ≠ 0 ∧ (1-α-β) * (b.charge W - P (tensorObj b.layout Z)) ≤
      α * excess b L + β * excess b G + W s * entropy α β

  geometry (s : Finset E) (b : Bundle E) (hb : b.On s) :
    (∀ (x : b.Index → K) (o : E), excess b x ≤ gather b o - b.charge W) ∧
    excess b (0 : b.Index → K) = 0 ∧
    ∃ o : E, (∀ y, gather b o ≤ gather b y) ∧
      gather b o - b.charge W ≤ Metric.diam (s : Set E) * bits b.Index

  parity (b : Bundle E) (Z : b.Index → K)
      (h : ∀ i, Grid 2 1 (b.Y K i - Z i)) :
    Z ≠ 0 ∧ b.charge W ≤ P (tensorObj b.layout Z)

  trace_bound (s : Finset E) (b : Bundle E) (hb : b.On s)
      (Z L G : b.Index → K) (α β : ℝ) (h : Split (b.Y K) Z L G α β) :
    (1-α-β) * (b.charge W - P (tensorObj b.layout Z)) ≤
      (α+β) * Metric.diam (s : Set E) * bits b.Index + W s * Real.logb 2 3

class Barrier : Prop where
  sharp (K E : Type) [RCLike K] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E]
      (flat : AdmitsRationalPrice E) : Sharp K E
  entropy_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    entropy a b ≤ Real.logb 2 3

/-- Family of correlation tests. -/
def Accurate (h : Obj K E → ℝ) : Prop :=
  ∀ (s : Finset E) (b : Bundle E) (_ : b.On s) (x : b.Index → K),
    0 < cosine x (b.Y K) →
    b.charge W ≤ h (tensorObj b.layout x) + W s * Real.logb 2 ((cosine x (b.Y K)^2)⁻¹)

def oneLabel {S : Type} (s : Finset S) (hs : s.Nonempty)
    (A : Type) [Fintype A] [Nonempty A] : Bundle S where
  J := Unit
  P _ := s
  A _ := A
  loc _ := (↑)
  neP _ := hs.to_subtype

structure Agreement : Prop where
  -- 8.3
  accurate : Accurate K E P
  equality (s : Finset E) (hs : s.Nonempty)
      (A : Type) [Fintype A] [Nonempty A] (r : Finset A) (hr : r.Nonempty) :
    let b := oneLabel s hs A
    let x : b.Index → K := fun i => if ∀ a, i () a ∈ r then b.Y K i else 0
    let z := tensorObj b.layout x
    let g := cosine x (b.Y K)
    0 < g ∧ g^2 = r.card / (Fintype.card A : ℝ) ∧
      (∀ p : Spatial K E, p.1 z = W s * Real.logb 2 r.card) ∧
      b.charge W = P z + W s * Real.logb 2 ((g^2)⁻¹)

  -- 8.4
  simultaneous :
    ∃ μ : Measure (Spatial K E), IsProbabilityMeasure μ ∧
      (∀ x, Integrable (fun p => p.1 x) μ) ∧
      let h := fun x => ∫ p, p.1 x ∂μ
      Accurate K E h ∧ (∀ x y, x ≠ 0 → y ≠ 0 → h (x*y) = h x + h y)

class Correlation : Prop where
  agreement (K E : Type) [RCLike K] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E]
      (flat : AdmitsRationalPrice E) : Agreement K E

/-- Product of binary wires joining opposite unit vectors;
includes standard basis directions. -/
def Opposite (b : Bundle E) : Prop :=
  Probes b ∧ ∀ j, ∃ x : E, ‖x‖ = 1 ∧ b.ends j = {-x,x}

/-- 8.5. -/
class Coordinate : Prop where
  bound (E : Type) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E] (flat : AdmitsRationalPrice E) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
    ∀ (K : Type) [RCLike K] (b : Bundle E), Opposite E b →
      IsLeast (Set.range (fun o => gather b o - b.charge W)) 0 ∧
      ∀ (B n : ℕ), 1 ≤ n → n = Fintype.card b.J →
      ∀ (Z : b.Index → K), (∀ i, Grid 2 (-(B:ℤ)) (Z i)) →
      (∀ i, ∃ m, Grid 2 (4*n : ℕ) m ∧
        ‖b.Y K i - Z i - m‖ ≤ ((2:ℝ)^(4*n))⁻¹) →
      let u := P (tensorObj b.layout Z)
      Z ≠ 0 ∧ 2*n - u ≤ C * (1 + Real.logb 2 (1 + B / (n:ℝ))) ∧
      (n₀ ≤ n → B ≤ n^2 → 2*n - u < Real.sqrt n)

end OAI.NumberTheory.Transcendence.TensorRate.Copy
