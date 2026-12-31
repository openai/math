module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Graph
public import OAI.NumberTheory.Langlands.Layout.Supported
public import OAI.NumberTheory.Langlands.Defect
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Panel.PanelBundle
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.FinPlace.Relative
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Frobenius incidence packets for smooth test and height

Theorem statements as predicate interfaces.

* `Smooth.PacketTheorem`: two-scale incidence, near the scale of the very short
  interval and far for the test function. A small (only rapid) defect budget
  on the near graph. A sharper one on the far graph, usable for rank motion.
* `Height.PacketTheorem`: four-corner layouts refining shared vertex layouts,
  with neighbors and an erasure certificate for the far corner.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets

open Filter Real

variable {K K₀ : GField} {C : Ac.{0}} [Abel C] [Measured C] {X : C}

def weight (p : FinPlace ℚ) : ℝ := log p.q / p.q

def rapid (T : ℝ) : ℝ := exp (-((log T)^2))

structure Allowed (bad : Set (FinPlace ℚ)) (D T : ℝ) (K : GField) : Prop where
  unram (p) : p ∉ bad → p.Unram K
  rd : log (NumberField.rootDiscr K) ≤ T ^ D

/-- Finite collection of labelled vertices. -/
structure Pins (K : GField) where
  I : Type
  [finite : Fintype I]
  label : I → K.G
  slope : I → ℝ

attribute [instance] Pins.finite

/-- Arithmetic property of an edge. -/
structure Link (bad : Set (FinPlace ℚ)) (T : ℝ)
    (a b : Pins K) (i : a.I) (j : b.I) (p : FinPlace ℚ) : Prop where
  good : p ∉ bad
  frob : ∃ g : AbsGal ℚ, K.proj (g * p.aFrob * g⁻¹) * a.label i = b.label j
  log : |b.slope j + Real.log p.q - a.slope i| ≤ exp (-(T ^ 2))

structure Row (K : GField) (X : C) extends Pins K where
  lay : Layout X I

/-- Layout refinement with arithmetic on all positive blocks. -/
structure Stitch (bad : Set (FinPlace ℚ)) (T : ℝ) (a b : Row K X) where
  lay : Layout X (a.I × b.I)
  defect : lay.defect (len C) ≤ rapid T
  left : lay.Refines (len C) a.lay Prod.fst (rapid T)
  right : lay.Refines (len C) b.lay Prod.snd (rapid T)
  prime : a.I × b.I → FinPlace ℚ
  link (e) : 0 < rk (lay.split.block e) →
    Link bad T a.toPins b.toPins e.1 e.2 (prime e)

namespace Smooth

/-- Error tolerance for far graph. -/
def sharp (η T : ℝ) : ℝ := exp ((-1/2 + 2*η) * T)

abbrev Idx (low : K₀.G → Row K X) := Σ g, (low g).I

structure Packet (le : K₀ ≤ K) (bad : Set (FinPlace ℚ)) (η μ T : ℝ) (X : C) where
  c : ℝ
  center : c ∈ Set.Icc (0 : ℝ) 1
  low : K₀.G → Row K X
  high : K₀.G → Row K X
  far : Pins K
  slope_low (g i) : (low g).slope i ∈ Set.Icc c (c + exp (-η*T))
  slope_high (g i) : |(high g).slope i + η*T| ≤ T ^ (0.7 : ℝ)
  slope_far (j) : |far.slope j + T| ≤ μ + 4
  label_low (g i) : GField.res le ((low g).label i) = g
  label_high (g i) : GField.res le ((high g).label i) = g
  defect_low (g) : (low g).lay.defect (len C) ≤ sharp η T
  defect_high (g) : (high g).lay.defect (len C) ≤ rapid T
  pair (g g') : Stitch bad T (low g) (high g')
  obs : Idx low → Sb X
  prob : Idx low → far.I → ℝ
  represents (g) : (low g).lay.Represents (fun i => obs ⟨g, i⟩)
  graph : RankMotion.Graph (sharp η T) K₀.d obs prob
  prime : Idx low → far.I → FinPlace ℚ
  link (i j) : prob i j ≠ 0 →
    Link bad T (low i.1).toPins far i.2 j (prime i j)
  factor : Idx low → ℝ
  coeff (i) : |factor i - (2 * (μ + 4))⁻¹| ≤ sharp η T
  mass (i p) : |log p.q - T| ≤ μ →
    ∑ j, ({p} : Set _).indicator (fun _ => prob i j) (prime i j) = factor i * weight p

def PacketTheorem : Prop :=
  ∀ (K₀ : GField) (bad : Set (FinPlace ℚ)) (D η μ : ℝ),
    bad.Finite → 0 < η → η < 1/16 → 0 < μ →
      ∀ᶠ T in atTop, ∀ (K : GField) (le : K₀ ≤ K), Allowed bad D T K →
        ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
          ∃ p : Panel.Normal Ω rate, Nonempty (Packet le bad η μ T p.X)

end Smooth

namespace Height

inductive Side (K₀ : GField)
  | frame (g : K₀.G)
  | main
  | spare

def Side.center (T s : ℝ) : Side K₀ → ℝ
  | .frame _ => 0
  | .main => (T - s) / 2
  | .spare => (T - s) / 2 + 5

variable {I J : Type} {bad : Set (FinPlace ℚ)} {T : ℝ}

/-- Packed part. -/
def part (e : Layout X I) (s : Set I) : Sb X := e.pack.push (e.split.part s)

/-- Erasure certificate. When `0 < m`, have at least `1/(B*m)` disjoint
batches. -/
def Batches (B δ m : ℝ) (e : Layout X I) (s : Set I) (f : Layout X J) : Prop :=
  0 < m → ∃ (n : ℕ) (t : Fin n → Set J), 1 ≤ B*m*n ∧
    Pairwise (Function.onFun Disjoint t) ∧ ∀ i,
      rk (part e s ⊓ part f (t i)ᶜ) ≤ δ ∧
      rk (part e sᶜ ⊓ part f (t i)) ≤ δ

def mass (u : Finset (FinPlace ℚ)) : ℝ := u.sum weight

def size {a b : Row K X} (e : Stitch bad T a b) (u : Finset (FinPlace ℚ)) : ℝ :=
  rk (e.lay.split.part (e.prime ⁻¹' u))

def Test (T : ℝ) (u : Finset (FinPlace ℚ)) : Prop :=
  ∀ p ∈ u, log p.q ∈ Set.Icc T (T + 1)

structure Packet (le : K₀ ≤ K) (bad : Set (FinPlace ℚ)) (B T s : ℝ) (X : C) where
  low : Side K₀ → Row K X
  high : Side K₀ → Row K X
  slope_low (a i) : |(low a).slope i - a.center T s| ≤ 2
  slope_high (a i) : |(high a).slope i + s + a.center T s| ≤ 2
  label_low (g i) : GField.res le ((low (.frame g)).label i) = g
  label_high (g i) : GField.res le ((high (.frame g)).label i) = g
  defect_low (a) : (low a).lay.defect (len C) ≤ rapid T
  defect_high (a) : (high a).lay.defect (len C) ≤ rapid T
  pair (a b) : Stitch bad T (low a) (high b)
  upper (a b u) : size (pair a b) u ≤ B * mass u
  lower (u) : Test T u → mass u / B - rapid T ≤ size (pair .main .main) u
  left (u : Finset _) : Batches B (rapid T) (mass u)
    (pair .main .main).lay ((pair .main .main).prime ⁻¹' u) (pair .main .spare).lay
  right (u : Finset _) : Batches B (rapid T) (mass u)
    (pair .main .main).lay ((pair .main .main).prime ⁻¹' u) (pair .spare .main).lay

def PacketTheorem : Prop :=
  ∀ (K₀ : GField) (bad : Set (FinPlace ℚ)) (D α : ℝ),
    bad.Finite → 0 < α → α < 1 →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ᶠ T in atTop, ∀ (K : GField) (le : K₀ ≤ K), Allowed bad D T K →
          ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
            ∃ p : Panel.Normal Ω rate, Nonempty (Packet le bad B T (T ^ α) p.X)

end Height
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
