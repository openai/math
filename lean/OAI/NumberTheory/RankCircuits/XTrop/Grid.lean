module

public import Mathlib.Data.Rat.Cast.CharZero
public import OAI.NumberTheory.RankCircuits.Trop.Operations
public import Mathlib.Algebra.Field.Subfield.Basic
import OAI.NumberTheory.RankCircuits.Trop.Tactic

/-!
A "grid" is a way of deriving gaps.

* Field grid: a coefficient field at some growth scale, i.e.,
  all nonzero elements are magnitude-equivalent (at that scale).
* Discrete grid: a subring with minimum positive element 1.

For example, in hyperreals we have the hyperintegers,
the standard reals, and representatives of residues.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tropic.X

open Growth

variable (k : Kit)

def Gap (x : k.K) := (0 < x → 1 ≤ x) ∧ (x < 0 → x ≤ -1)

namespace Gap

theorem pos (x : k.K) (h : Gap k x) (p : ¬ x ≤ 0) : 0 ≤ x - 1 :=
  sub_nonneg.mpr (h.left (lt_of_not_ge p))

theorem neg (x : k.K) (h : Gap k x) (n : ¬ 0 ≤ x) : x + 1 ≤ 0 :=
  by have := h.right (lt_of_not_ge n); trop

theorem lower (x : k.K) (h : Gap k x) (nz : x ≠ 0) : 1 ≼ x := by
  unfold Gap at h; trop

end Gap

structure Grid where
  scalar : Bool
  ring : Subring k.K
  g : k.K
  unit : scalar = true → ∀ x ∈ ring, x ≼ₐ[g] 1
  inv : scalar = true → ∀ x ∈ ring, x⁻¹ ∈ ring
  discrete : scalar = false → ∀ x ∈ ring, Gap k x


namespace G

variable (r : Grid k)

def Mem (x : k.K) := x ∈ r.ring

theorem upper (x : k.K) (hx : Mem k r x) (h : r.scalar = true) :
    x ≼ₐ[r.g] 1 := r.unit h x hx

theorem gap (x : k.K) (hx : Mem k r x) (h : r.scalar = false) :
    Gap k x := r.discrete h x hx

theorem lower (x : k.K) (hx : Mem k r x) (h : r.scalar = true) (nz : x ≠ 0) :
    1 ≼ₐ[r.g] x := by
  trop only [nz, r.unit h x⁻¹ (r.inv h x hx)]

local notation "M" => Mem k r

theorem zero : M 0 := r.ring.zero_mem

theorem one : M 1 := r.ring.one_mem

theorem nat (n : ℕ) : M n := natCast_mem r.ring n

theorem int (n : ℤ) : M n := intCast_mem r.ring n

abbrev integerCast : ℤ → k.K := Int.cast

theorem invert (x y : k.K) (hx : M x) (e : x⁻¹ = y) (s : r.scalar = true) : M y :=
  e ▸ r.inv s x hx

theorem pow (x y : k.K) (n : ℕ) (hx : M x) (e : x^n = y) : M y :=
  e ▸ r.ring.pow_mem hx n

theorem add (x y z : k.K) (hx : M x) (hy : M y) (e : x+y=z) : M z :=
  e ▸ r.ring.add_mem hx hy

theorem sub (x y z : k.K) (hx : M x) (hy : M y) (e : z+y=x) : M z := by
  rw [eq_sub_of_add_eq e]
  exact r.ring.sub_mem hx hy

theorem mul (x y z : k.K) (hx : M x) (hy : M y) (e : x*y=z) : M z :=
  e ▸ r.ring.mul_mem hx hy

theorem hi (x y : k.K) (hx : M x) (hy : M y) : M (max x y) :=
  (max_choice x y).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)

theorem lo (x y : k.K) (hx : M x) (hy : M y) : M (min x y) :=
  (min_choice x y).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)

theorem abs' (x : k.K) (hx : M x) : M |x| :=
  hi k r x (-x) hx (r.ring.neg_mem hx)

theorem multiple (x y : k.K) (m : ℕ) (hx : M x)
    (e : (1:ℕ) • y = m • x) : M y := by
  rw [one_nsmul] at e
  rw [e,nsmul_eq_mul]
  exact r.ring.mul_mem (nat k r m) hx

theorem scale (x y : k.K) (n m : ℕ) (hx : M x)
    (e : (n+1) • y = m • x) (h : r.scalar = true) : M y := by
  rw [nsmul_eq_mul,nsmul_eq_mul] at e
  have hn := (Nat.cast_ne_zero (R:=k.K)).mpr (Nat.succ_ne_zero n)
  rw [← inv_mul_cancel_left₀ hn y, e]
  exact r.ring.mul_mem (r.inv h _ (nat k r _)) (r.ring.mul_mem (nat k r _) hx)

end G

namespace Grid

def lattice (D : Subring k.K) (h : ∀ x ∈ D, Gap k x) : Grid k where
  scalar := false
  ring := D
  g := 2
  unit := by simp
  inv := by simp
  discrete _ := h

def field (F : Subfield k.K) (g : k.K) (h : ∀ x ∈ F, x ≼ₐ[g] 1) : Grid k where
  scalar := true
  ring := F.toSubring
  g := g
  unit _ := h
  inv _ _ hx := F.inv_mem hx
  discrete := by simp

theorem ints (n : ℤ) : Gap k (n:k.K) := by
  constructor
  · intro h
    exact_mod_cast Int.add_one_le_of_lt (Int.cast_pos.mp h)
  · intro h
    have : n < 0 := by exact_mod_cast h
    have : n ≤ -1 := by omega
    exact_mod_cast this

def integral : Grid k :=
  lattice k (Int.castRingHom k.K).range (by rintro _ ⟨n,rfl⟩; exact ints k n)

private theorem tinyNat (n : ℕ) : (n:k.K) ≼ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero]; trop
  | succ n _ => rw [Nat.cast_succ]; trop

private theorem tinyInt (n : ℤ) : (n:k.K) ≼ 1 := by
  cases n with
  | ofNat n => simpa using tinyNat k n
  | negSucc n =>
    rw [Int.cast_negSucc]
    trop [tinyNat k (n+1)]

def rational : Grid k :=
  field k (Rat.castHom k.K).fieldRange 2 (by
    rintro _ ⟨q,rfl⟩
    change (q:k.K) ≼ 1
    rw [Rat.cast_def]
    have hd : 1 ≤ (q.den:k.K) := by exact_mod_cast q.den_pos
    trop [tinyInt k q.num])

end Grid

end OAI.NumberTheory.RankCircuits.Tropic.X
