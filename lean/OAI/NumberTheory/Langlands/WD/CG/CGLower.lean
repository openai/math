module

public import OAI.NumberTheory.Langlands.WD.StringEnd
import Mathlib.Tactic.Module

/-!
# Clebsch–Gordan for strings: lowering operator and levels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD.CG

open WeilDegree

variable (k W : Type) [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

open scoped TensorProduct

def S (m : ℕ) : WD k W := string 1 FRep.openKer_one m

def e (m i : ℕ) : S k W m := gen (1 : FRep k W) FRep.openKer_one m i (1 : k)

variable (m : ℕ)

theorem e_of_lt {i : ℕ} (hi : m < i) : e k W m i = 0 := gen_of_lt _ _ _ hi _

theorem N_e (i : ℕ) : (S k W m).N (e k W m i) = e k W m (i + 1) :=
  N_gen (1 : FRep k W) _ m i (1 : k)

theorem ρ_e (g : W) (i : ℕ) :
    (S k W m).r.ρ g (e k W m i) = ((q W : k) ^ deg g) ^ i • e k W m i := by
  unfold S e
  rw [ρ_gen, map_smul]
  rfl


def proj (i : Fin (m + 1)) : S k W m →ₗ[k] k := LinearMap.proj i

theorem proj_e (j : Fin (m + 1)) (i : ℕ) :
    proj k W m j (e k W m i) = if j.val = i then 1 else 0 := rfl

def FAt (j : Fin (m + 1)) : S k W m →ₗ[k] k :=
  if hj : j.val + 1 < m + 1 then
    (((j.val : k) + 1) * (m - j.val)) • proj k W m ⟨_, hj⟩
  else 0

/-- Lowering on one string. -/
def F : Module.End k (S k W m) := LinearMap.pi (FAt k W m)

theorem proj_F (x : S k W m) (j : Fin (m + 1)) :
    proj k W m j (F k W m x) = FAt k W m j x := rfl

theorem F_e_zero : F k W m (e k W m 0) = 0 := by
  funext j
  change FAt k W m j (e k W m 0) = 0
  unfold FAt
  split
  · simp [proj_e]
  · rfl

theorem F_e_succ (i : ℕ) :
    F k W m (e k W m (i + 1)) = (((i : k) + 1) * (m - i)) • e k W m i := by
  funext j
  change FAt k W m j (e k W m (i + 1)) =
    (((i : k) + 1) * (m - i)) • proj k W m j (e k W m i)
  by_cases hj : j.val = i
  · subst i
    unfold FAt
    split
    · simp [proj_e]
    · simp [show j.val = m by omega]
  · unfold FAt
    split <;> simp [proj_e, hj]

theorem N_F_e (i : ℕ) :
    (S k W m).N (F k W m (e k W m i)) =
      F k W m ((S k W m).N (e k W m i)) + (2 * (i : k) - m) • e k W m i := by
  rw [N_e, F_e_succ]
  cases i
  · rw [F_e_zero, map_zero]; push_cast; module
  · rw [F_e_succ, map_smul, N_e]; push_cast; module

variable (n : ℕ)

def T : WD k W := (S k W m).tensor (S k W n)

def low : Module.End k (T k W m n) :=
  (F k W m).rTensor (S k W n) + (F k W n).lTensor (S k W m)

def pureTensor : S k W m →ₗ[k] S k W n →ₗ[k] T k W m n := TensorProduct.mk _ _ _

def v (i j : ℕ) : T k W m n := pureTensor k W m n (e k W m i) (e k W n j)

theorem low_pure (x : S k W m) (y : S k W n) :
    low k W m n (pureTensor k W m n x y) =
      pureTensor k W m n (F k W m x) y + pureTensor k W m n x (F k W n y) := by
  change (F k W m).rTensor (S k W n) (x ⊗ₜ[k] y) + (F k W n).lTensor (S k W m) (x ⊗ₜ[k] y) = _
  rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]; rfl

theorem N_pure (x : S k W m) (y : S k W n) :
    (T k W m n).N (pureTensor k W m n x y) =
      pureTensor k W m n ((S k W m).N x) y + pureTensor k W m n x ((S k W n).N y) :=
  N_tensor_tmul (S k W m) (S k W n) x y

theorem N_v (i j : ℕ) :
    (T k W m n).N (v k W m n i j) =
      v k W m n (i + 1) j + v k W m n i (j + 1) := by
  unfold v; rw [N_pure, N_e, N_e]

/-- Level: spanned by the simple tensors in positions adding to ℓ. -/
inductive Level (ℓ : ℤ) : T k W m n → Prop
  | zero : Level ℓ 0
  | add {x y} : Level ℓ x → Level ℓ y → Level ℓ (x + y)
  | smul (c : k) {x} : Level ℓ x → Level ℓ (c • x)
  | gen (i j : ℕ) (he : (i : ℤ) + j = ℓ) : Level ℓ (v k W m n i j)

variable {k W m n} {ℓ : ℤ} {x : T k W m n}

theorem Level.ρ (h : Level k W m n ℓ x) (g : W) :
    (T k W m n).r.ρ g x = (((q W : k) ^ deg g) ^ ℓ) • x := by
  induction h with
  | zero => rw [map_zero, smul_zero]
  | add _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, smul_add]
  | smul _ _ ih => rw [map_smul, ih, smul_comm]
  | gen i j he =>
    change TensorProduct.map ((S k W m).r.ρ g) ((S k W n).r.ρ g)
      (e k W m i ⊗ₜ[k] e k W n j) = _
    rw [TensorProduct.map_tmul, ρ_e, ρ_e, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul, ← pow_add, ← he, ← Nat.cast_add,
      zpow_natCast]
    rfl

theorem Level.N_low (h : Level k W m n ℓ x) :
    (T k W m n).N (low k W m n x) =
      low k W m n ((T k W m n).N x) + (2 * (ℓ : k) - m - n) • x := by
  induction h with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, smul_add]; abel
  | smul _ _ ih => simp only [map_smul, ih, smul_add]; rw [smul_comm _ (2 * _ - _ - _)]
  | gen i j he =>
    simp only [v, low_pure, N_pure, map_add, N_F_e, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, ← he]
    push_cast
    module

theorem Level.lower (h : Level k W m n ℓ x) : Level k W m n (ℓ - 1) (low k W m n x) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ ih₁ ih₂ => rw [map_add]; exact .add ih₁ ih₂
  | smul _ _ ih => rw [map_smul]; exact .smul _ ih
  | gen i j he =>
    rw [v, low_pure]
    apply Level.add
    · cases i with
      | zero => rw [F_e_zero, map_zero, LinearMap.zero_apply]; exact .zero
      | succ i =>
        rw [F_e_succ, map_smul, LinearMap.smul_apply]
        exact .smul _ (.gen i j (by omega))
    · cases j with
      | zero => rw [F_e_zero, map_zero]; exact .zero
      | succ j =>
        rw [F_e_succ, map_smul]
        exact .smul _ (.gen i j (by omega))

theorem Level.lower_pow (h : Level k W m n ℓ x) (r : ℕ) :
    Level k W m n (ℓ - r) ((low k W m n ^ r) x) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, ← sub_sub]
    exact ih.lower

theorem Level.raise (h : Level k W m n ℓ x) (hx : (T k W m n).N x = 0) (r : ℕ) :
    (T k W m n).N ((low k W m n ^ (r + 1)) x) =
      (((r : k) + 1) * (2 * ℓ - m - n - r)) • ((low k W m n ^ r) x) := by
  induction r with
  | zero => simpa [hx] using h.N_low
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, (h.lower_pow (r + 1)).N_low, ih, map_smul,
      pow_succ', Module.End.mul_apply]
    push_cast
    module

/-- From a tail vector in ker N, manufacture heads. -/
theorem Level.has_head (h : Level k W m n ℓ x) (hx : (T k W m n).N x = 0) (hne : x ≠ 0)
    (r : ℕ) (hr : (r : ℤ) ≤ 2 * ℓ - m - n) :
    ∃ y, Level k W m n (ℓ - r) y ∧
      ((T k W m n).N ^ (r + 1)) y = 0 ∧
      ((T k W m n).N ^ r) y ≠ 0 := by
  refine ⟨_, h.lower_pow r, ?_⟩
  induction r with
  | zero => simpa using And.intro hx hne
  | succ r ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (by omega)
    constructor
    · rw [pow_succ, Module.End.mul_apply, h.raise hx r, map_smul, ih₁, smul_zero]
    · rw [pow_succ, Module.End.mul_apply, h.raise hx r, map_smul]
      refine smul_ne_zero (mul_ne_zero ?_ ?_) ih₂
      · exact_mod_cast Nat.succ_ne_zero r
      · have : 2 * ℓ - m - n - r ≠ 0 := by omega
        exact_mod_cast this

end OAI.NumberTheory.Langlands.WD.CG
