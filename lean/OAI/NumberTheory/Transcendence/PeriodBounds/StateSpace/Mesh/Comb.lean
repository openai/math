module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.PoolClaims

/-!
# More precision on coarse and fine labels

*p-adic Schanuel* L11198–11207, *Arithmetic estimates* L10622–79.
As in PoolClaims (see there for notation and other conclusions).
* The deterministic geometry, including what is exceptional.
* The actual cutting thresholds, with both event costs.
* Summability, even in both parameters in the fine estimates.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
namespace Pool.Comb
open Cube Filter OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena OAI.NumberTheory.Transcendence.MixedTate.Interpolation

variable [Digit] {I : Type} [Fintype I] {n : ℕ}

/-! ### Pieces and exceptions -/

/-- Site in some piece, permutation within tolerance. Same as Grid's
`Cube.lands`. -/
def fitsAt (s : Finset (Wall I)) (f : (I → ℝ) → I → ℝ)
    (p : Equiv.Perm (box I n)) (K : ℝ) (x : box I n) : Prop :=
  x.site ∈ off s ∧ dist (p x).site (f x.site) ≤ K * mesh n

/-- Physical coordinates → cube-scale coordinates. -/
def scale (n : ℕ) (z : I → ℝ) := (tick (n:ℤ))⁻¹ • z

/-- z (physical coordinates) is in x's piece. -/
def shares (s : Finset (Wall I)) (x : box I n) (z : I → ℝ) : Prop :=
  scale n z ∈ off s ∧ SamePiece s x.site (scale n z)

/-- Off tolerance failures and with clearance r. -/
def regular (s : Finset (Wall I)) (f : (I → ℝ) → I → ℝ)
    (p : Equiv.Perm (box I n)) (K r : ℝ) (x : box I n) : Prop :=
  fitsAt s f p K x ∧ ∀ z, dist x.xy z ≤ r → shares s x z

structure Pieces (b K : ℝ) (s : Finset (Wall I)) (f : (I → ℝ) → I → ℝ)
    (p : Equiv.Perm (box I n)) : Prop where
  /-- Most sites regular. -/
  cost : (unif _).prob (fun x => ¬regular s f p K 1 x) ≤ b
  /-- Both sites regular outside an exceptional event. Here p itself
  is the inverse permutation; `x`, `x'` are still on the "old" side
  and `p.symm (x ω)` is on the "new" side. -/
  cost_pair {k : ℤ} {Ω : Type} {μ : Law Ω} {x x' : Ω → box I n}
      (pair : Paired p.symm k μ x x') :
    let ok y := regular s f p K 1 (p.symm y)
    μ.prob (fun ω => ¬(ok (x ω) ∧ ok (x' ω))) ≤ 2 * b

  coarse (x : box I n) :
    let z := fun j => ((⌊x.xy j⌋ : ℤ) : ℝ)
    dist x.xy z ≤ 1 ∧
    (fitsAt s f p K x → shares s x z →
      rss (p x).xy (coarsePrediction f x) ≤
        √(Nat.card I) * (1 + K * tick (-(n:ℤ))))

  /-- Also used for the inverse, x and y then on the new side. -/
  fine (x y : box I n) (k : ℤ) (hk : k ≤ 0) (same : through k x = through k y) :
    (dist x.xy y.xy ≤ tick k ∧ tick k ≤ 1) ∧
    (fitsAt s f p K x → fitsAt s f p K y → shares s x y.xy →
      rss (p x).xy (p y).xy ≤
        √(Nat.card I) * (tick k + 2 * (K * tick (-(n:ℤ)))))

def PieceTest : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (K : ℝ),
   ∃ b : Bond, ∀ {n} {g : Matrix I I ℝ} {p : Equiv.Perm (box I n)} {s f},
    star g * g = 1 → Tracks K s g f p →
    (∀ x : box I n, scale n x.xy = x.site) ∧ Pieces (b.fee n) K s f p

/-! ### Cutting -/

/-- Near an integer within fraction t (block-side units). -/
def nip (t u : ℝ) : Prop :=
  u - ⌊u⌋ ≤ t ∨ (⌊u⌋ : ℝ) + 1 - u ≤ t

structure Cut (k : ℤ) (t : ℝ) {Ω : Type} (μ : Law Ω)
    (x y : Ω → I → ℝ) : Prop where
  crosses (ω) (j) (h : blocks k (x ω) j ≠ blocks k (y ω) j) :
    nip t (x ω j / tick k) ∨ tick k * t < |x ω j - y ω j|
  edge (j) : μ.prob (fun ω => nip t (x ω j / tick k)) ≤ 4 * t
  spike :
    ∑ j, μ.prob (fun ω => tick k * t ≤ |x ω j - y ω j|) ≤ Nat.card I * (5 * t^2)

structure CutTest : Prop where
  tick_pos (k : ℤ) : 0 < tick k
  coarse (I : Type) [Fintype I] [DecidableEq I] (K : ℝ) (i : ℕ) :
    ∀ᶠ n in atTop,
      ∀ {g : Matrix I I ℝ} {p : Equiv.Perm (box I n)} {s f},
      star g * g = 1 → Tracks K s g f p →
      Cut i (√(tick (-(i:ℤ)))) (unif _) (fun x => (p x).xy) (coarsePrediction f)
  fine (I : Type) [Fintype I] [DecidableEq I] (K : ℝ) (R i : ℕ) :
    ∀ᶠ n in atTop,
      ∀ {g : Matrix I I ℝ} {p : Equiv.Perm (box I n)} {s f},
      star g * g = 1 → Tracks K s g f p →
      ∀ {Ω : Type} {μ : Law Ω} {x x'}, Paired p (cutoff R i) μ x x' →
        Cut (-(R:ℤ)) (√(tick (-((R+i:ℕ):ℤ)))) μ
          (fun ω => (x ω).xy) (fun ω => (x' ω).xy)

/-! ### Deep fees -/

/-- As in Estimates.fine, with an envelope decaying in R+i. -/
def DeepTest : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℝ),
    ∃ (a : Bond) (C : ℝ) (rows : ℕ → Bond), 0 < C ∧
     (∀ R i, (rows R).fee i = a.fee (R+i)) ∧
     (Summable fun t : ℕ × ℕ => a.fee (t.1 + t.2)) ∧
     ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (K : ℝ),
      ∃ b : Bond, ∀ (R i : ℕ) (ε : ℝ), 0 ≤ ε → ∀ᶠ n in atTop,
       (Region.dark R).all ι ≤ radial n ∧
       ∀ {g : Matrix (κ × ι) (κ × ι) ℝ} {p : Equiv.Perm (box (κ × ι) n)} {s f},
        star g * g = 1 → Tracks K s g f p →
        ∀ {Ω : Type} {μ : Law Ω} {x x'}, Paired p (cutoff R i) μ x x' →
          FineTest (rows R) C ε L (b.fee n) R i μ x x'

end Pool.Comb

open Pool.Comb

def CombClaim : Prop := ∀ [Digit], PieceTest ∧ CutTest ∧ DeepTest

end OAI.NumberTheory.Transcendence.PeriodBounds
