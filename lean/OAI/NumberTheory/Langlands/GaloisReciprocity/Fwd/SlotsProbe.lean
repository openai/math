module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Signal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Slot crossings and probes

Paper 8 packet pitch readings. Across aperture at p we compare markers
shifted by j log p. Positive probe uses first a narrow short high slot translated
by a very large integer N (tending to infinity first), then makes it arbitrarily
thin. Samples of the probe on a low box U use primes that shift the high
band (backwards) fully inside U, at maximum aperture depth.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections

variable {L : ℝ}

def RatBox (B : Box L) : Prop :=
  B.band.lo ∈ Set.range ((↑) : ℚ → ℝ) ∧ B.band.hi ∈ Set.range ((↑) : ℚ → ℝ) ∧
    B.age ∈ Set.range ((↑) : ℚ → ℝ)

def shifted (p : Nat.Primes) (j : ℤ) (I : FBand L) : FBand L :=
  I.shift (j * logPrime p)

/-- Maximum depth to which the lens inclusion from age `B.age` into age `a` is required. -/
def aperture (p : Nat.Primes) (j : ℤ) (B : Box L) (a : ℝ) : ℝ :=
  (a - B.age) * min B.band.lower (shifted p j B.band).lower * logPrime p

structure Lens (p : Nat.Primes) (j : ℤ) (B C : Box L) (r : ℝ) : Prop where
  band : shifted p j B.band ≤ C.band
  age : B.age < C.age
  pos : 0 < r
  le : r ≤ aperture p j B C.age

/-- Disjoint modulo log p. -/
def Off (p : Nat.Primes) (I J : FBand L) : Prop :=
  ∀ j, Disjoint (shifted p j I).region J.region

def Apart (B C : Box L) : Prop := Disjoint B.band.region C.band.region

def Partners (d : ℝ) (B C : Box L) : Prop := Apart B C ∧ B.mass + C.mass = d

def Family (d : ℝ) (s : Finset (Box L)) : Prop :=
  (s : Set (Box L)).Pairwise Apart ∧ ∑ B ∈ s, B.mass ≤ d

/-- High-slot test sequence. -/
structure Probe (L : ℝ) where
  outerU : Ultrafilter ℕ
  innerU : Ultrafilter ℤ
  ref : ℕ → Box L


namespace Probe

abbrev Index := ℕ × ℤ

variable (q : Probe L)

abbrev outer : Filter ℕ := q.outerU

/-- Outer then inner ultrafilter. -/
def ultra : Ultrafilter Index :=
  q.outerU.bind fun k => q.innerU.map (k, ·)

abbrev flt : Filter Index := q.ultra

def high (i : Index) : Box L := (q.ref i.1).shift i.2

structure Valid : Prop where
  large : (q.innerU : Filter ℤ) ≤ atTop
  lo : ∀ k, (q.ref k).band.lo = 0
  narrow : Tendsto (fun k => (q.ref k).band.len) q.outer (𝓝 0)
  thin : Tendsto (fun k => (q.ref k).age) q.outer (𝓝 0)
  rational : ∀ k, RatBox (q.ref k)

def scale (i : Index) : ℝ := Real.exp (i.2 : ℝ)

def beta (i : Index) : ℝ := scale i * (q.high i).mass

def samples (U : Set Nat.Primes) (B : Box L) (i : Index) : Finset Nat.Primes :=
  primesIn U ((q.ref i.1).band.hi - B.band.hi) ((q.ref i.1).band.lo - B.band.lo) i.2

def depth (B : Box L) (i : Index) (p : Nat.Primes) : ℝ :=
  (B.age - (q.high i).age) * scale i * weightP p

def total (U : Set Nat.Primes) (B : Box L) (i : Index) (f : Nat.Primes → ℝ) : ℝ :=
  (∑ p ∈ q.samples U B i, f p) / q.beta i

end Probe
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
