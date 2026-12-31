module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite

/-!
# Vehicle criterion for sliding
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Slide Filter Topology

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
  {K : Kite M ι L} {n : ℕ}
variable {G F : FlagChain L n} {C : ∀ i, G.Cell i} {J : ∀ i, F.Cell i}
variable {p q : Price n} {i : Fin n} {A B R η δ ε l : ℝ}
variable {x : M.Probe ι} {Y : M.Sq ι}

structure Click (R : ℝ) (p q : Price n) (i : Fin n) (l : ℝ) : Prop where
  pos : 0 < l
  before : Box R p
  after : Box R q
  step (j) : p j = q j + if j = i then l else 0

/-- Cost for velocity v in vertical metric Y. -/
def rent (Y : M.Sq ι) (v : M.Probe ι) :=
  M.a * M.eval (M.inv Y) (M.square v)

variable (G)

/-- Input rank captured by a cell cut. -/
def bonus (c : G.Cell i) (u : L) :=
  rk (u ⊓ c.val) - rk (u ⊓ G.lo i)

namespace Kite
variable (K)

/-- Upper bound on bonus unlock. -/
def Cap (x : M.Probe ι) (p : Price n) (l : ℝ) (c : G.Cell i) (b : ℝ) :=
  ∀ u, K.h x u ≠ ⊥ →
    (K.h x u).toReal - G.charge p u + l * bonus G c u ≤ K.W G x p + b


abbrev rate (Y : M.Sq ι) : Fin (n+1) → ℝ :=
  fun k => K.d Y (G.cut k)

structure Photo (Y : M.Sq ι) (lo δ : ℝ)
    (U : ℝ → M.Probe ι → Price n → ℝ)
    (x v : M.Probe ι) (p q : Price n) (l : ℝ) (c t : G.Cell i) : Prop where
  ok : K.reg t.val
  rank : K.W G x q - K.W G x p = l * rk t
  unlock : K.Cap G x p l c (l * rk (t ⊓ c))
  speed : ∀ᶠ h in 𝓝[>] (0 : ℝ),
    (U h (x + h • v) (shift q (h * rent Y v)) -
      U h (x + h • v) (shift p (h * rent Y v)) -
      (K.W G x q - K.W G x p)) / h ≤
      l * (K.d Y t.val - lo) + δ

def sales (y : Fin (n+1) → ℝ) (p : Price n) :=
  ∑ i, p i * (y i.succ - y i.castSucc)

/-- Approximation on a box, at a flag. The data y may be the vertical
flag values at a nearby (target) flag. -/
structure Kart (J : ∀ i, G.Cell i) (Y : M.Sq ι) (y : Fin (n+1) → ℝ)
    (A R δ : ℝ)
    (U : ℝ → M.Probe ι → Price n → ℝ) : Prop where
  lip : ∃ k : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x x' p p',
    ‖x‖ ≤ R → ‖x'‖ ≤ R → Box R p → Box R p' →
    |U h x p - U h x' p'| ≤ k * (‖x-x'‖ + ‖p-p'‖)

  steady : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x p, ‖x‖ ≤ R → Box R p →
    |U h x p - K.W G x p| ≤ δ
  high {x s} : ‖x‖ ≤ R → Box R s → (∀ i, A * ‖x‖^2 + 1 ≤ s i) →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), U h x s = K.W G x s
  low {x t} : ‖x‖ ≤ R → Box R t → (∀ i, t i ≤ -(A * ‖x‖^2 + 1)) →
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      K.e (M.square x) Y - sales y t - δ ≤ (U h x t - K.W G x t) / h
  capture {x : _} {p q : Price n} {i : _} {l : _} : ‖x‖ ≤ R-1 → Click (R-1) p q i l →
    ∀ v, ∃ t, K.Photo G Y (y i.castSucc) δ U x v p q l (J i) t

structure Close (C : ∀ i, G.Cell i) (F : FlagChain L n)
    (J : ∀ i, F.Cell i) (δ : ℝ) : Prop where
  cut (k) : rdist (G.cut k) (F.cut k) ≤ δ
  mark (i : _) : rdist (C i).val (J i).val ≤ δ

def Road (C : ∀ i, G.Cell i) (Y : M.Sq ι) (A : ℝ) :=
  ∀ R, 1 < R → ∀ δ : ℝ, 0 < δ → ∃ F J U,
    Close G C F J δ ∧ K.Kart F J Y (K.rate G Y) A R δ U

abbrev SessionOK (C : ∀ i, G.Cell i) (Y : M.Sq ι) (A : ℝ) :=
  ∀ B, 0 ≤ B →
    Certificate (K.W G) (rent Y) (fun x => K.e (M.square x) Y)
      (K.total G Y) (K.call G Y B C) A (K.penalty G B C)

end Kite
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
