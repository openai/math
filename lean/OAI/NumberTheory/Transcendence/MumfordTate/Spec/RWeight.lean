module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.Basic

/-!
# Monodromy weight filtration
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

/-- Monodromy weight filtration (centered at zero). -/
def mw (N : M) (a : ℤ) : Submodule ℂ (n → ℂ) :=
  ⨆ (j : ℕ) (k : ℕ) (_ : (k:ℤ)-j ≤ a),
    LinearMap.range (N^j).toLin' ⊓ LinearMap.ker (N^(k+1)).toLin'

/-- Columns assigned total weight zero. -/
def FitsMW (N S : M) (w : n → ℤ) : Prop :=
  (∀ i, S.col i ∈ mw N (w i)) ∧ ∑ i, w i = 0

open Classical in
/-- Growth degree of the determinant denominator. -/
def mwDegree (N : M) : ℕ :=
  if h : ∃ w, ∃ S : M, IsUnit S ∧ FitsMW N S w then
    (∑ i, (h.choose i)^2).toNat / 2
  else 0

theorem mw_mono (N : M) : Monotone (mw N) := by
  intro a b hab
  unfold mw
  exact iSup_mono fun j => iSup_mono fun k => iSup_mono' fun h => ⟨h.trans hab, le_rfl⟩

variable {N : Matrix n n ℂ} {a : ℤ} {v : n → ℂ}

lemma mw_le {s : Submodule ℂ (n → ℂ)} :
    mw N a ≤ s ↔ ∀ (j k : ℕ), (k:ℤ) - j ≤ a → ∀ x : n → ℂ,
      N^(k+1) *ᵥ N^j *ᵥ x = 0 → N^j *ᵥ x ∈ s := by
  simp only [mw, iSup_le_iff]
  refine forall_congr' fun j => forall_congr' fun k => forall_congr' fun _ => ?_
  constructor
  · exact fun h x hx => h ⟨⟨x, rfl⟩, hx⟩
  · rintro h _ ⟨⟨x, rfl⟩, hx⟩; exact h x hx

lemma mem_mw {j k : ℕ} (ha : (k:ℤ) - j ≤ a) (h : N^(k+1) *ᵥ N^j *ᵥ v = 0) :
    N^j *ᵥ v ∈ mw N a := (mw_le.mp le_rfl) j k ha v h

lemma mw_lower (hv : v ∈ mw N a) : N *ᵥ v ∈ mw N (a-2) := by
  change v ∈ (mw N _).comap N.toLin'
  refine (mw_le.mpr ?_) hv
  intro j k h x hx
  change N *ᵥ N^j *ᵥ x ∈ mw N (a-2)
  cases k with
  | zero => simp only [Nat.zero_add, pow_one] at hx; rw [hx]; exact zero_mem _
  | succ k =>
    rw [mulVec_mulVec, ← pow_succ']
    refine mem_mw (k := k) (by omega) ?_
    rwa [pow_succ' N j, mulVec_mulVec, ← mul_assoc, ← pow_succ, ← mulVec_mulVec]

lemma mw_stable {Z : M} {c : ℂ} (hZ : Z*N - N*Z = c • N)
    (hv : v ∈ mw N a) : Z *ᵥ v ∈ mw N a := by
  have hp (r : ℕ) : Z*N^r = N^r*Z + (r*c) • N^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc,
          sub_eq_iff_eq_add.mp hZ, mul_add, Matrix.mul_smul, Matrix.smul_mul,
          Nat.cast_succ, add_mul, one_mul, add_smul, mul_assoc]
      abel
  change v ∈ (mw N a).comap Z.toLin'
  refine (mw_le.mpr ?_) hv
  intro j k ha x hx
  change Z *ᵥ N^j *ᵥ x ∈ mw N a
  rw [mulVec_mulVec, hp, add_mulVec, smul_mulVec, ← mulVec_mulVec]
  refine add_mem (mem_mw ha ?_) (Submodule.smul_mem _ _ (mem_mw ha hx))
  rw [mulVec_mulVec, ← pow_add] at hx ⊢
  rw [mulVec_mulVec, eq_sub_iff_add_eq.mpr (hp _).symm,
    sub_mulVec, smul_mulVec, ← mulVec_mulVec, hx]
  simp

lemma mw_commute {Z : M} (hZ : Commute Z N) (hv : v ∈ mw N a) :
    Z *ᵥ v ∈ mw N a :=
  mw_stable (c := 0) (by rw [zero_smul, sub_eq_zero]; exact hZ) hv

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
