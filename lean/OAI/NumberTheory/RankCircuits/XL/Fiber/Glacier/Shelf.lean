module
public import OAI.NumberTheory.RankCircuits.XL.Auto.Duo
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Drift
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Delta
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Tests
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Auto.GL2

/-- Pair matching positive-normalized determinant to cyclotomic action. -/
abbrev Link := Duo cyclHat

variable (q : Primes)

/-- Single-slot, determinant one. -/
def slot (x : Gq q) (hx : x.det = 1) : Link :=
  ⟨hereG q x, 1, by rw [map_one, dpos_local q hx]⟩

/-- Integral version. -/
def tab (k : Kq q) (hk : k.det = 1) : Link :=
  slot q (kin q k) (by simp [hk])

/-- A matched inertia and local-unit action. -/
def tie (t : GLoc q) (ht : t ∈ inertia q) (k : Kq q)
    (e : k.det = cycl q (loc q t)) : Link :=
  ⟨hereK q k, loc q t, inertia_dpos q ht k e⟩

/-- The diagonal tie. -/
def bow (t : GLoc q) (ht : t ∈ inertia q) : Link :=
  tie q t ht (mirror q t) (det_diagA _)

/-- Frobenius lift, matched to inverse diagonal. -/
def skid : Link :=
  ⟨(hereG q (diagA (uniformizer q)))⁻¹, loc q (glide q), glide_dpos q⟩

variable {W : Type} [AddCommGroup W] [DistribMulAction Link W]

/-- Fixed by SL part of given level. -/
def Held (U : Subgroup (Kq q)) (w : W) : Prop :=
  ∀ k (e : k.det = 1), k ∈ U → tab q k e • w = w

/-- Fixed under diagonal ties with sufficiently deep diagonal. -/
def Bound (w : W) : Prop :=
  ∃ m, ∀ t (ht : t ∈ inertia q), mirror q t ∈ ball q m → bow q t ht • w = w

/-- Vanishing of all SL translates of a residue read
(with kernel `R`). -/
def invisible (R : AddSubgroup W) : AddSubgroup W where
  carrier := {w | ∀ k (e : k.det = 1), tab q k e • w ∈ R}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun hx hy k e => by rw [smul_add]; exact R.add_mem (hx k e) (hy k e)
  neg_mem' := fun hx k e => by rw [smul_neg]; exact R.neg_mem (hx k e)

/-- Expected graph space. -/
def ice (R C : AddSubgroup W) : AddSubgroup W :=
  C ⊓ invisible q R

/-- Stable under links using Galois at q. -/
def Anchored (H : AddSubgroup W) : Prop :=
  ∀ a : Link, (∃ t, a.base = loc q t) → ∀ w ∈ H, a • w ∈ H

/-- A graph rectangle with equivariance. -/
structure Channel (J : AddSubgroup W) (D : W → Gq q → Gq q → Additive ℂˣ) :
    Prop extends Rectangle J D where
  move (w : W) : w ∈ J → ∀ a : Link, ∀ g, a.ga = hereG q g →
    ∀ t ∈ inertia q, a.base = loc q t →
      ∀ x y, D (a • w) x y = D w (g⁻¹ * x) (g⁻¹ * y)
  slide (w : W) : w ∈ J → ∀ x y,
    D (skid q • w) x y =
      q.val • D w (diagA (uniformizer q) * x) (diagA (uniformizer q) * y)

/-- Geometry specifications for residue kernel `R` and Cartier space `C`,
with positive tolerance `b`. -/
structure Shelf (R C : AddSubgroup W) (b : ℕ) : Prop where
  pos : 0 < b

  anchor : Anchored q C
  residue (a : Link) (t) : a.base = loc q t → (evG q a.ga).c = 0 →
    ∀ w ∈ R, a • w ∈ R

  r_upper (w : W) (x) : slot q (upper x) (det_upper x) • w - w ∈ R
  r_inertia (w : W) (t) (ht : t ∈ inertia q) : bow q t ht • w - w ∈ R
  r_froben (w : W) : skid q • w - q.val • w ∈ R

  graph (w : W) : w ∈ ice q R C → w ≠ 0 →
    ∃ D, Channel q (ice q R C) D ∧ ∃ x y, D w x y ≠ 0

  plain (w : W) : Held q ⊤ w → b • w ∈ C
  lift (w : W) : w ∈ C → Held q (flag q 1) w →
    ∃ y ∈ C, Held q ⊤ y ∧ y - b • w ∈ R
  differences (w : W) : Bound q w →
    ∀ a : Link, a.base = 1 → evG q a.ga = 1 → (∀ l, (evG l a.ga).det = 1) →
      a • w - w ∈ C

  wild (w : W) : Held q (ball q 1) w →
    ∀ t (ht : t ∈ North.wild q), bow q t (wild_le_inertia q ht) • w - w ∈ C
  torus : ∃ (k : Kq q) (e : k.det = cycl q (loc q (tau q))),
    orderOf (GL2.map PadicInt.toZMod k) = q.val ^ 2 - 1 ∧
    ∀ w : W, Held q (ball q 1) w →
      ∑ i ∈ Finset.range (q.val + 1), tie q (tau q) (tau_mem q) k e ^ i • w ∈ C
