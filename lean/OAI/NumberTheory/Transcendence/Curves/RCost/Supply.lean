module

public import OAI.NumberTheory.Transcendence.Curves.Cover.FrameDefs
public import OAI.NumberTheory.Transcendence.Curves.Taylor.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Tape
public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs
public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
public import Mathlib.RingTheory.Trace.Defs
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs

/-!
# The arithmetic estimate for growing-cover jet circuits (§B.4 of P1)

Interface between section estimates (R+V) and the archimedean jet machine (L, B).
Single gate version; auxiliary scalar parameters, one per station.

* State uses the sheet algebra with additional coordinates indexed by `P`.
* We need short sections and short *dual* sections for every state degree.
  This way we don't need arithmetic gauges on jets, including cusp jets:
  probe values against the short duals using the trace.
* Endpoint is an ordinary point near the cusp. The physical coordinates on jets
  are given by the individual sheets.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace RCost

open Polynomial Filter
open scoped PowerSeries Kronecker
open MumfordTate.L MatrixApprox

variable {L : Line ℚ} {A : Cover L}

section
variable {S P M P' M' : Type} (F : A.Frame S)

def traced (u : A) : ℚ[X] :=
  L.poly (Algebra.trace L.R A u)

def pair [Fintype P] (v u : P → A) : ℚ[X] :=
  traced (∑ i, v i * u i)

def vector (u : P → A) : S × P → ℚ[X] :=
  fun (s,p) => F.coordPoly s (u p)

def covector (v : P → A) : S × P → ℚ[X] :=
  fun (s,p) => traced (v p * F s)

/-- Pair two sections across a cusp operation. -/
def read [Fintype S] [Fintype P] [Fintype P']
    (v : P' → A) (u : P → A)
    (f : Matrix ((S × P') × M') ((S × P) × M) ℚ⟦X⟧) (b : M') (w : M) : ℚ⟦X⟧ :=
  ∑ i, (covector F v i : ℚ⟦X⟧) *
    ∑ j, f (i,b) (j,w) * (vector F u j : ℚ⟦X⟧)

variable [Fintype S] [DecidableEq S] {x : ℂ}
  (e : S ≃ A.Fiber (algebraMap ℚ ℂ) x)

def sheetMatrix : Matrix S S ℂ⟦X⟧ :=
  Matrix.of fun i j => A.taylor (e i).1 (F j)

def sheetG (m : ℕ) : Matrix (Fin m × S) (Fin m × S) ℂ :=
  conv m m (sheetMatrix F e) * (shiftMatrix m m x ⊗ₖ 1)

def physical [DecidableEq P] (m : ℕ) :
    Matrix (Fin m × S × P) (Fin m × S × P) ℂ :=
  (sheetG F e m ⊗ₖ (1 : Matrix P P ℂ)).submatrix
    (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm

/-- Per-state shortness requirement (primal or dual).
`h` is a bound already in the log scale. -/
def Many (P : Type) [Fintype P] (ρ h : ℝ) (n : ℕ)
    (Allowed : (P → A) → Prop) : Prop :=
  ∃ (r : ℕ) (u : Fin r → P → A),
    (1-ρ) * n * A.deg * Fintype.card P ≤ (r:ℝ) ∧
    LinearIndependent ℚ u ∧
    (∀ i, Allowed (u i)) ∧
    (∀ i p, u i p ∈ A.W ((n:ℤ)-1)) ∧
    (∀ i p (s : A.Pt (algebraMap ℚ ℂ)), ‖A.z s‖ ≤ 1 → ‖s (u i p)‖ ≤ Real.exp h)

end

variable {S : Type} [Fintype S] [DecidableEq S] {P M : ℕ → Type}
variable [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
variable [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
variable {D : ℕ}

abbrev Slots (S : Type) (P : ℕ → Type) (i : ℕ) := S × P i

def stations (f : Fin D → Steps (Slots S P) M ℚ⟦X⟧) (p : ℕ → ℂ) :
    Steps (Slots S P) M ℂ⟦X⟧ :=
  fun i => ∑ r, p i ^ r.val • (f r i).map (PowerSeries.map (algebraMap ℚ ℂ))

def Cleared (d : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, d*x = z

def GQ (x : ℂ) : Prop := ∃ d : ℕ, 0 < d ∧ (d:ℂ) * x ∈ Arith.gaussian

structure Bounds (F : A.Frame S) (t : Tape ℂ) (m stages : ℕ) (ρ h B : ℝ)
    (f : Fin D → Steps (Slots S P) M ℚ⟦X⟧)
    (d : ℕ) (pr du : ∀ i, (P i → A) → Prop) : Prop where
  sizeP (i) : i ≤ stages → Fintype.card (P i) ≤ Real.exp h
  sizeM (i) : i ≤ stages → Fintype.card (M i) ≤ Real.exp h
  sizeA : A.deg ≤ Real.exp h
  sizeD : D ≤ Real.exp h
  sizeB (i) : i ≤ stages →
    (m:ℝ) * A.deg * Fintype.card (P i) * Fintype.card (M i) ≤ B
  primal (i j) : i ≤ stages → j ≤ t.depth → Many (P i) ρ h (t.len m j) (pr i)
  dual (i j) : i ≤ stages → j ≤ t.depth → Many (P i) ρ h (t.len m j) (du i)
  den_pos : 0 < d
  den_le : d ≤ Real.exp h
  trace {i v u} : i ≤ stages → du i v → pr i u → ∀ j, Cleared d ((pair v u).coeff j)
  cusp {i v u} : i < stages → du (i+1) v → pr i u → ∀ r b w (j : ℕ),
    j < t.len m t.depth →
    let z := PowerSeries.coeff j (read F v u (f r i) b w)
    Cleared d z ∧ ‖(z:ℂ)‖ ≤ Real.exp h

abbrev State (S : Type) (P : ℕ → Type) (m i : ℕ) := Fin m × S × P i

abbrev Gate (S : Type) (P M : ℕ → Type) (m stages : ℕ) :=
  Matrix (State S P m stages × M stages) (State S P m 0 × M 0)

/-- `ar` (arithmetic) relates to `raw` (in global frame coordinates)
via state-side gauges. Forward gauges cost ≤ `h` in physical coordinates;
the reverse comparison needs no size control. -/
def Cut {m stages : ℕ} (ρ h : ℝ)
    (Gin : Matrix (State S P m 0) (State S P m 0) ℂ)
    (Gout : Matrix (State S P m stages) (State S P m stages) ℂ)
    (raw ar : Gate S P M m stages ℂ) : Prop :=
  (∃ U V W, MatSmall h (Gin * U) ∧ V = W * Gout ∧ MatSmall h W ∧
    LowRank ρ (ar - (V ⊗ₖ 1) * raw * (U ⊗ₖ 1))) ∧
  (∃ U V, LowRank ρ (raw - (V ⊗ₖ 1) * ar * (U ⊗ₖ 1)))

def GoodCmp {x : ℂ} (F : A.Frame S) (e : S ≃ A.Fiber (algebraMap ℚ ℂ) x)
    (t : Tape ℂ) (m stages : ℕ) (ρ h : ℝ)
    (f : Fin D → Steps (Slots S P) M ℚ⟦X⟧)
    (a : Gate S P M m stages (MvPolynomial ℕ qbar)) : Prop :=
  ∀ p, Cut ρ h (physical F e m) (physical F e m)
    (t.gate m stages (stations f p)) (a.map (MvPolynomial.eval₂Hom (algebraMap qbar ℂ) p))

open Arith in
def LowHeight {I J : Type} (a : Matrix I J (MvPolynomial ℕ qbar)) (c : ℝ) : Prop :=
  (∃ h : Emb qbar → ℝ, Emb.light h ∧ Emb.mean qbar h ≤ c ∧ (∀ v, 0 ≤ h v) ∧
    ∀ (v : Emb qbar) (p : ℕ → completedAt v.base), (∀ i, ‖p i‖ ≤ 1) →
    MatSmall (h v) (a.map (MvPolynomial.eval₂Hom v.cHom p))) ∧
  -- Effectively just two conjugates.
  (∀ (σ : qbar →+* ℂ), (∀ i : qbar, (i:ℂ) = Complex.I → σ i = Complex.I) →
    ∀ p, a.map (MvPolynomial.eval₂Hom σ p) =
         a.map (MvPolynomial.eval₂Hom (algebraMap qbar ℂ) p))

/-- Small-height gate from short primal and dual sections.
Here `δ` controls the rank tolerance,
`ρ` controls the required proportion of short sections.
`H` controls input growth and `C` output growth (constants per m).
`B` is any common upper bound on the dimensions at gate boundaries;
the rank error is ≤ δ B. -/
class Supply : Prop where
  spec (L : Line ℚ) (x : ℂ) (hx : GQ x)
      (hx' : L.d.eval₂ (algebraMap ℚ ℂ) x ≠ 0)
      (t : Tape ℂ) (stages : ℕ)
      (ht : ∀ i, i < stages → ∀ j < t.depth, GQ (t.center i j))
      (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ H : ℝ, 1 ≤ H → ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ m : ℕ in atTop,
    ∀ (A : Cover L)
      (S : Type) [Fintype S] [DecidableEq S]
      (P M : ℕ → Type)
      [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
      [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
      (F : A.Frame S) (e : S ≃ A.Fiber (algebraMap ℚ ℂ) x)
      (D : ℕ) (f : Fin D → Steps (Slots S P) M ℚ⟦X⟧) (B : ℝ) d pr du,
    Bounds F t m stages ρ (H*m) B f d pr du →
    ∃ a, GoodCmp F e t m stages (δ * B) (C*m) f a ∧ LowHeight a (C*m)

end RCost
end OAI.NumberTheory.Transcendence.Curves
