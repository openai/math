module

public import OAI.NumberTheory.ShaAV.MX.Path.Tracks
public import OAI.NumberTheory.ShaAV.MX.Path.Key
public import Mathlib.Data.Matrix.Basic

/-!
# Block operators on jets

Here jet row labels carry a site, packet multi-index and (reversed)
probe degree. Given one operator per site, restrict it to the row labels.
The restricted matrix describes the action up to overflow from dropped
monomials. If operators are triangular for the componentwise order,
there is no error even in compositions.
-/

public section
noncomputable section

open Classical MvPowerSeries

namespace SAV.MX.Path

variable {σ G R : Type*} [CommRing R] (w : σ → ℕ) (N k : ℕ)
variable (T U : G → Op (Unit ⊕ σ) R)

def block : Matrix (Row G w N k) (Row G w N k) R :=
  Matrix.of fun x y => if x.1.1 = y.1.1
    then coeff (key x) (T x.1.1 (monomial (key y) 1)) else 0

variable {w N k}

lemma block_apply [DecidableEq G] (x y : Row G w N k) :
    block w N k T x y = if x.1.1 = y.1.1
      then coeff (key x) (T x.1.1 (monomial (key y) 1)) else 0 := by
  unfold block
  simp only [Matrix.of_apply]
  split <;> simp_all

variable {r : (Unit ⊕ σ →₀ ℕ) → (Unit ⊕ σ →₀ ℕ) → Prop}

lemma block_support (ht : ∀ g, Tracks r (T g)) {x y : Row G w N k}
    (hne : block w N k T x y ≠ 0) :
    x.1.1 = y.1.1 ∧ r (key y) (key x) := by
  rw [block_apply] at hne
  split at hne
  · exact ⟨‹_›, (ht _).monomial hne⟩
  · contradiction

lemma block_id [DecidableEq (Row G w N k)] :
    block w N k (fun _ : G => LinearMap.id (R := R)) = 1 := by
  ext x y
  rw [block_apply, LinearMap.id_apply, Matrix.one_apply]
  split
  · rename_i hg
    rw [coeff_monomial]
    have := key_ext hg
    split
    · rw [if_pos (this ‹_›)]
    · rw [if_neg]; grind
  · rw [if_neg]; grind

variable [Fintype (Row G w N k)]

variable (w N k) in
private def clip (g : G) (f : MvPowerSeries (Unit ⊕ σ) R) : MvPowerSeries (Unit ⊕ σ) R :=
  ∑ y : Row G w N k,
    if g = y.1.1 then coeff (key y) f • monomial (key y) 1 else 0

private lemma coeff_clip (g : G) (f : MvPowerSeries (Unit ⊕ σ) R) (d : Unit ⊕ σ →₀ ℕ) :
    coeff d (clip w N k g f) = if Visible w N k d then coeff d f else 0 := by
  rw [clip, map_sum]
  split
  · rename_i hv
    obtain ⟨x,rfl,rfl⟩ := hv.exists_key g
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · simp
    intro y _ hy
    split
    · rename_i hg
      rw [map_smul, coeff_monomial_ne (mt (key_ext hg) (Ne.symm hy)), smul_zero]
    · rw [map_zero]
  · rename_i hv
    apply Finset.sum_eq_zero
    intro y _
    have : d ≠ key y := by rintro rfl; exact hv (visible_key y)
    split
    · rw [map_smul, coeff_monomial_ne this, smul_zero]
    · rw [map_zero]

/-- Any discrepancy between true and restricted action comes from
an omitted input coefficient along a tracking edge. -/
lemma block_error (ht : ∀ g, Tracks r (T g)) (x : Row G w N k)
    (v : Row G w N k → R) (f : MvPowerSeries (Unit ⊕ σ) R)
    (hv : ∀ y, x.1.1 = y.1.1 → v y = coeff (key y) f)
    (hne : coeff (key x) (T x.1.1 f) ≠ ∑ y, block w N k T x y * v y) :
    ∃ d, ¬ Visible w N k d ∧ coeff d f ≠ 0 ∧ r d (key x) := by
  have hclip : coeff (key x) (T x.1.1 (clip w N k x.1.1 f)) =
      ∑ y, block w N k T x y * v y := by
    rw [clip, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [block_apply]
    split
    · rw [map_smul, map_smul, smul_eq_mul, hv y ‹_›, mul_comm]
    · simp
  rw [← hclip, ← sub_ne_zero, ← map_sub, ← map_sub] at hne
  obtain ⟨d, hd, hr⟩ := ht _ _ _ hne
  rw [map_sub, coeff_clip] at hd
  split at hd
  · simp at hd
  · exact ⟨d, ‹_›, by simpa using hd, hr⟩

lemma block_exact (ht : ∀ g, Tracks (· ≤ ·) (T g)) (x : Row G w N k)
    (v : Row G w N k → R) (f : MvPowerSeries (Unit ⊕ σ) R)
    (hv : ∀ y, x.1.1 = y.1.1 → v y = coeff (key y) f) :
    ∑ y, block w N k T x y * v y = coeff (key x) (T x.1.1 f) := by
  by_contra h
  obtain ⟨_, hnv, _, hle⟩ := block_error T ht x v f hv (Ne.symm h)
  exact hnv ((visible_key x).mono hle)

lemma block_mul (ht : ∀ g, Tracks (· ≤ ·) (T g)) :
    block w N k T * block w N k U = block w N k (fun g => (T g).comp (U g)) := by
  ext x y
  let f := if x.1.1 = y.1.1 then U x.1.1 (monomial (key y) 1) else 0
  rw [Matrix.mul_apply, block_exact T ht x (fun z => block w N k U z y) f]
  · rw [block_apply]
    unfold f
    split
    · rfl
    · simp
  intro z hz
  rw [block_apply, ← hz]
  unfold f
  split
  · rfl
  · simp

end SAV.MX.Path
