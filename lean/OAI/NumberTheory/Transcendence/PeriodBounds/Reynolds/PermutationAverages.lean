module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationAction
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.ProductProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter

/-!
# Product projection via permutation averages

Pins for the explicit averaging construction in *Arithmetic estimates* §D.5 / *p-adic Schanuel* §7.
The states here in the replica completion may or may not be healthy;
the construction also works within healthy states.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds

open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology SurfaceEnergy
open scoped Classical

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Reel

variable {R : Type 1} [GateSystem R] [Coherent R]
variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X]
variable [∀ A, Nonempty (X A)]
variable {A B C D : Reel R} {m k : ℕ}

section Objects
variable (a : A.birth ≤ m) (b : B.birth ≤ m)

/-- Permutation average on the first sublist; cutoff m, window k. -/
def gust (k : ℕ) (x : Rep X (A ◇ B)) : Rep X (A ◇ B) :=
  av fun σ : Equiv.Perm (Sun k) => gyre a b σ x

/-- Invariants. -/
def calm (k : ℕ) : Set (Rep X (A ◇ B)) :=
  {x | ∀ σ : Equiv.Perm (Sun k), gyre a b σ x = x}

def stagnant : Set (Rep X (A ◇ B)) := ⋂ k, calm a b k

/-- Window limit. -/
def still : Rep X (A ◇ B) → Rep X (A ◇ B) :=
  project (stagnant a b)

end Objects

/-- Explicit permutation averaging. -/
class GustLaw (X : R → Type 1) [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X]
    [∀ A, Nonempty (X A)] [∀ A, Space (X A)] : Prop where
  closed_calm {A B : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m) (k : ℕ) :
    IsClosed (calm (X := X) a b k) ∧ Geoconvex (calm (X := X) a b k)
  closed_stagnant {A B : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m) :
    IsClosed (stagnant (X := X) a b) ∧ Geoconvex (stagnant (X := X) a b)
  antitone_calm {A B : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m) :
    Antitone (calm (X := X) a b)
  monotone_stagnant {A B : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m) {n : ℕ} (h : m ≤ n) :
    stagnant (X := X) a b ⊆ stagnant (a.trans h) (b.trans h)
  stagnant_put {A B : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m)
      (u : X (A.obj m)) (v : Rep X B) :
    put a u ⊠ v ∈ stagnant a b
  split_stagnant {A B : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m) :
    stagnant (X := X) a b ⊆ Split.products
  switch_stagnant {A B : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m) {x : Rep X (A ◇ B)}
      (hx : x ∈ stagnant a b) :
    run switchG (x ⊠ x) = x ⊠ x
  gust_projects {A B : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m) (k : ℕ) (x : Rep X (A ◇ B)) :
    Projects (calm a b k) x (gust a b k x)
  still_projects {A B : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m) (x : Rep X (A ◇ B)) :
    Projects (stagnant a b) x (still a b x)
  tendsto_gust {A B : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m) (x : Rep X (A ◇ B)) :
    Tendsto (fun k => gust a b k x) atTop (𝓝 (still a b x))
  tendsto_still {A B : Reel R} {f : ℕ → ℕ} (hf : Tendsto f atTop atTop)
      (a : ∀ i, A.birth ≤ f i) (b : ∀ i, B.birth ≤ f i) (x : Rep X (A ◇ B)) :
    Tendsto (fun i => still (a i) (b i) x) atTop (𝓝 (Split.part x))
  gust_mem {A B : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m) {k : ℕ}
      {s : Set (Rep X (A ◇ B))} (hc : IsClosed s) (hg : Geoconvex s)
      {x} (h : ∀ σ : Equiv.Perm (Sun k), gyre a b σ x ∈ s) :
    gust a b k x ∈ s
  still_mem {A B : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m)
      {s : Set (Rep X (A ◇ B))} (hc : IsClosed s) (hg : Geoconvex s)
      {x} (h : ∀ k (σ : Equiv.Perm (Sun k)), gyre a b σ x ∈ s) :
    still a b x ∈ s
  parallel_gust {A B : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m)
      (ℓ : Line (Rep X (A ◇ B))) (h : ∀ t, ℓ t ∈ stagnant a b) {x} (hx : x ∈ ℓ.parallel) :
    (∀ k (σ : Equiv.Perm (Sun k)), gyre a b σ x ∈ ℓ.parallel) ∧
    (∀ k, Projects (calm a b k ∩ ℓ.parallel) x (gust a b k x)) ∧
    Projects (stagnant a b ∩ ℓ.parallel) x (still a b x)
  gust_weave {A B C D : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m)
      (c : C.birth ≤ m) (d : D.birth ≤ m) (k : ℕ)
      (x : Rep X (A ◇ B)) (y : Rep X (C ◇ D)) :
    gust (both a c) (both b d) k (run weaveG (x ⊠ y)) =
      run weaveG (gust a b k x ⊠ gust c d k y)
  still_weave {A B C D : Reel R} {m : ℕ} (a : A.birth ≤ m) (b : B.birth ≤ m)
      (c : C.birth ≤ m) (d : D.birth ≤ m)
      (x : Rep X (A ◇ B)) (y : Rep X (C ◇ D)) :
    still (both a c) (both b d) (run weaveG (x ⊠ y)) =
      run weaveG (still a b x ⊠ still c d y)

class FourierGates : Prop where
  law {R : Type 1} [GateSystem R] [Coherent R]
      (X : R → Type 1) [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X]
      [∀ A, Nonempty (X A)] [∀ A, Space (X A)] [Saturated X] :
    GustLaw X

attribute [instance] FourierGates.law

end OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds
