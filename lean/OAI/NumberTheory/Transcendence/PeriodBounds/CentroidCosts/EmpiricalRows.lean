module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.RowVolume
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.SimultaneousGeodesics
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Geometry

/-!
# Empirical rows and their limit

Claims for Dec9 *Arithmetic estimates* B3 L3832ff; *p-adic Schanuel* 7 matrix example,
including row statements from the proof around L3970+, L4042+.
Also identification API for pitches (singular log iff;
elementary divisor convention at finite place).

Uses the prior vocabulary, including imports with some
corresponding proofs (see Level).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
open Matrix MeasureTheory OAI.NumberTheory.Transcendence.Schanuel Spectrum ShiftedLattice Presentation ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Filter Topology
open scoped BigOperators

namespace Tuned

variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [Nonempty X]

/-- Full-row-rank pitches. -/
structure PitchFacts (f : ValuationType) : Prop where
  exists_pitch (M : Matrix X Y ℂ) (h : Surj M) : ∃ p, f.Pitched M p

  logs (M : Matrix X Y ℂ) (p) (h : f.Pitched M p) : f.rowLog M = ∑ i, p i

  unique (M : Matrix X Y ℂ) (p q) (h : f.Pitched M p) (k : f.Pitched M q) (u : ℝ → ℝ)
      (hu : Measurable u) :
    sample (u ∘ p) = sample (u ∘ q)

  square (M : Matrix X X ℂ) : f.rowLog M = Real.log (f.v M.det)

  scale (M : Matrix X Y ℂ) (p) (h : f.Pitched M p) (z : ℂ) (hz : z ≠ 0) :
    f.Pitched (z • M) (fun i => Real.log (f.v z) + p i)

  volume (o : Wheel) (h : f = o.fire) (g : Gen X) :
    o.vol (TensorArrays.collapse g) = o.t * f.rowLog g.mat / Fintype.card X

  /-- Gain in scaled log volume per dimension by adjoining a basis. -/
  gain (M : Matrix X Y ℂ) (p) (h : f.Pitched M p)
      (A : Matrix X X ℂ) (hA : Surj A)
      (t s : ℝ) (ht : 0 < t)
      (z : ℂ) (hz : z ≠ 0) (hs : t * Real.log (f.v z) = -s) :
    let S := fromCols A (z • (A * M))
    let err := t * (f.rowLog S - f.rowLog A) / Fintype.card X - 𝔼 i, (t * p i - s)⁺
    Surj S ∧ 0 ≤ err ∧ err ≤ t / 2 * Real.log 2 ∧ (f ≠ .arch → err = 0)

/-- Arch joined Gram. -/
structure Gram : Prop where
  gram (M : Matrix X Y ℂ) (r : ℝ) :
    let A := fromCols (1 : Matrix X X ℂ) ((Real.exp r : ℂ) • M)
    A * Aᴴ = 1 + (Real.exp (2*r) : ℂ) • (M * Mᴴ)
  rotate (M : Matrix X Y ℂ) (p) (h : ValuationType.arch.Pitched M p) :
    let A := fromCols (1 : Matrix X X ℂ) M
    ∃ U : Matrix X X ℂ, U * Uᴴ = 1 ∧
      (U * A) * (U * A)ᴴ = diagonal (fun i => 1 + (Real.exp (p i) : ℂ) ^ 2)

/-- Nonarchimedean row calculation. -/
structure Elementary [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup] (box : DenseValueField) [DecidableEq Y] : Prop where
  smith (K : Subfield ℂ) (M : Matrix X Y ℂ) (field : InMat K M) (h : Surj M) :
    ∃ (U : Matrix X X ℂ) (V : Matrix Y Y ℂ) (d : X → ℂ) (j : X → Y),
      InMat K U ∧ InMat K V ∧ (∀ i, d i ∈ K) ∧
      ValuedOrthonormalRows U ∧ ValuedOrthonormalRows V ∧ (∀ i, d i ≠ 0) ∧ Function.Injective j ∧
      M = U * diagonal d * probe j * V
  reads (M : Matrix X Y ℂ) (U : Matrix X X ℂ) (V : Matrix Y Y ℂ) (d : X → ℂ) (j : X → Y)
      (u : ValuedOrthonormalRows U) (v : ValuedOrthonormalRows V) (hd : ∀ i, d i ≠ 0) (hj : Function.Injective j)
      (eq : M = U * diagonal d * probe j * V) :
    (ValuationType.frost box).Pitched M (fun i => Real.log (ν (d i)))
  pad (M : Matrix X Y ℂ) (p) (h : (ValuationType.frost box).Pitched M p) :
    (ValuationType.frost box).Pitched (fromCols (1 : Matrix X X ℂ) M) (fun i => max (p i) 0)
  iso (M : Matrix X Y ℂ) (p) (h : (ValuationType.frost box).Pitched M p)
      (U : Matrix X X ℂ) (V : Matrix Y Y ℂ) (u : ValuedOrthonormalRows U) (v : ValuedOrthonormalRows V) :
    (ValuationType.frost box).Pitched (U * M * V) p
  minor (M : Matrix X Y ℂ) (p) (h : (ValuationType.frost box).Pitched M p) :
    IsGreatest (Set.range fun j => ν (M.submatrix id j).det) (∏ i, Real.exp (p i))
  price (o : Wheel) (eq : o.fire = ValuationType.frost box)
      (g : Gen X) (p) (hg : o.fire.Pitched g.mat p) (h : ℝ) (hh : 0 < h) :
    Real.log (o.face (TensorArrays.collapse g) h) = h * Real.log (∑ i, Real.exp (o.t * p i / h))

structure Samples : Prop where
  right (x : X → ℝ) (s : ℝ) :
    HasDerivWithinAt (fun t => 𝔼 i, (x i - t)⁺)
      (-(sample x : Measure ℝ).real (Set.Ioi s)) (Set.Ioi s) s
  tail (x : X → ℝ) (s : ℝ) (hs : 0 < s) :
    (𝔼 i, if s ≤ |x i| then |x i| else 0) ≤ (𝔼 i, (x i)^2) / s

variable {X Y}

/-- Generator at the zero site. -/
def site [Nonempty Y] (M : Matrix X Y ℂ) (h : Surj M) : Gen X :=
  ⟨.atom 0 Y, M, h⟩

variable {ι : Type} [OperatorBounds] (C : PriceSystem ι) (R S : Safe C.mood)

/-- Charged L² bounded. -/
def Bounded (p : ∀ i, S i → ℝ) : Prop :=
  ∃ L : ℝ, ∀ᶠ i in C.U, 𝔼 j, (C.t i * p i j) ^ 2 ≤ L

structure Rows (g : Twist R S) : Prop where
  origin : ∃ (h : ∀ i, Surj (g.mat i)) (P : BoundedGenerator C.mood S.bulk S),
    P.scroll.lat C = g.move C (zeroPt C R) ∧
    ∀ i, P.gen i = site _ (h i)
  joined (s : ℝ) (c : ι → ℂ) (k : ∀ i, c i ∈ C.K) (hc : ∀ i, c i ≠ 0)
      (hs : Tendsto (fun i => C.t i * Real.log (C.v (c i))) C.U (𝓝 (-s))) :
    ∃ (h : ∀ i, Surj (fromCols (1 : Matrix (S i) (S i) ℂ) (c i • g.mat i))) (P : BoundedGenerator C.mood S.bulk S),
      P.scroll.lat C = zeroPt C S ⊔ shift (g.move C (zeroPt C R)) (-s) ∧
      ∀ i, P.gen i = site _ (h i)
  limit (p : ∀ i, S i → ℝ) (hp : ∀ i, C.fire.Pitched (g.mat i) (p i))
      (b : Bounded C S p) :
    g.Active C ∧
    ∃ y : Room C S, y.val = g.move C (zeroPt C R) ∧
      let x := roomO C S
      let a i j := C.t i * p i j
      Tendsto (fun i => sample (a i)) C.U (𝓝 (relativeP x y)) ∧
      (∀ s, Tendsto (fun i => 𝔼 j, (a i j - s)⁺) C.U (𝓝 (call x y s))) ∧
      Tendsto (fun i => 𝔼 j, a i j) C.U (𝓝 (vol y - vol x)) ∧
      ∃ L, Tendsto (fun i => 𝔼 j, (a i j)^2) C.U (𝓝 L) ∧ dist x y ^ 2 ≤ L

structure LowRank (g : Twist R R)
    (rk : Tendsto (fun i => ((g.mat i - 1).rank : ℝ) / R.dim i) C.U (𝓝 0)) : Prop where
  fixed (h : g.Active C) (x : Ground C R) (hx : Same (zeroPt C R) x) : g.move C x = x
  arch (p : ∀ i, R i → ℝ) (hp : ∀ i, ValuationType.arch.Pitched (g.mat i) (p i)) :
    Tendsto (fun i => (Nat.card {j // p i j ≠ 0} : ℝ) / R.dim i) C.U (𝓝 0)

end Tuned

open Tuned

def TunedClaim : Prop :=
  (∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty X],
    Samples X ∧ (∀ f, PitchFacts X Y f) ∧ Gram X Y ∧ (∀ [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup] box, Elementary X Y box)) ∧
  OperatorBounds ∧ ∀ [OperatorBounds] (ι : Type) (C : PriceSystem ι) (R : Safe C.mood),
    (∀ S g, Rows C R S g) ∧ (∀ g h, LowRank C R g h) ∧
    ∀ (x y : Ground C R) r, Strip x y r →
      ∀ X M h, Strip (x.pull X M h) (y.pull X M h) r

end OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
