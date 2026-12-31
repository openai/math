module
public import OAI.Tactic.SIMD.Column

/-!
# Rank in sorted columns

A dictionary primitive. The function counts rows strictly below the key.
On nondecreasing columns, a rank can be certified via the two adjacent
entries.
-/

@[expose] public section
namespace OAI.Tactic.SIMD.Col

def countLT {w : Nat} (f : Col w) (x : BitVec w) : Nat → Nat
  | 0 => 0
  | i+1 => countLT f x i + if f i < x then 1 else 0

-- Lock to avoid accidentally reducing a large count.
opaque countLocked {w : Nat} (n : Nat) (f : Col w) (x : BitVec w) :
    {i // i = countLT f x n} := ⟨_, rfl⟩

def rank {w : Nat} (k n : Nat) (f : Col w) (x : BitVec w) : BitVec k :=
  BitVec.ofNat k (countLocked n f x).val

def rankCol (w k n : Nat) (f q : Col w) : Col k :=
  fun i => rank k n f (q i)

def Sorted {w : Nat} (n : Nat) (f : Col w) : Prop :=
  ∀ i, i+1<n → f i ≤ f (i+1)

variable {w k n : Nat} {f : Col w} {x : BitVec w}

theorem Sorted.mono (hs : Sorted n f) {i j} (hij : i ≤ j) (hj : j<n) : f i ≤ f j := by
  induction hij with
  | refl => exact BitVec.le_refl _
  | @step j _ ih => exact BitVec.le_trans (ih (by omega)) (hs j hj)

theorem rank_eq (hs : Sorted n f) (r : Nat) (hr : r ≤ n)
    (hl : 0<r → f (r-1) < x) (hg : r<n → x ≤ f r) :
    rank k n f x = BitVec.ofNat k r := by
  have aux (i) (hi : i ≤ n) : countLT f x i = min i r := by
    induction i with
    | zero => simp [countLT]
    | succ i ih =>
      rw [countLT, ih (by omega)]
      by_cases h : i < r
      · have h₁ := hl (by omega)
        have h₂ := hs.mono (i := i) (j := r-1) (by omega) (by omega)
        have : f i < x := BitVec.lt_def.mpr (Nat.lt_of_le_of_lt (BitVec.le_def.mp h₂) (BitVec.lt_def.mp h₁))
        rw [ite_eq_left this]
        omega
      · have h₁ := hg (by omega)
        have h₂ := hs.mono (i := r) (j := i) (by omega) (by omega)
        have h₃ := BitVec.le_def.mp (BitVec.le_trans h₁ h₂)
        have : ¬ f i < x := by rw [BitVec.lt_def]; omega
        rw [ite_eq_right this]
        omega
  rw [rank, (countLocked n f x).property, aux n (by omega), Nat.min_eq_right hr]

end OAI.Tactic.SIMD.Col
