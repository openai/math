module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Width band

Legs have strictly increasing widths, less than one multiplicative
period. Auxiliary widths need only be positive. Integrating over
leg times converts these widths to vertex prices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter Topology

variable {n : ℕ} {α : Type*} {p : ℕ}

structure InBand (p : ℕ) (w : Fin n ⊕ α → ℝ) : Prop where
  pos : ∀ j, 0 < w j
  mono : StrictMono (w ∘ Sum.inl)
  ratio : ∀ a b, w (.inl a) < p * w (.inl b)

variable {w v : Fin n ⊕ α → ℝ} {r : ℝ}

lemma InBand.add (hw : InBand p w) (hv : InBand p v) :
    InBand p (w+v) where
  pos _ := add_pos (hw.pos _) (hv.pos _)
  mono _ _ h := add_lt_add (hw.mono h) (hv.mono h)
  ratio a b := by
    rw [Pi.add_apply,Pi.add_apply,mul_add]
    exact add_lt_add (hw.ratio a b) (hv.ratio a b)

lemma InBand.smul (hw : InBand p w) (hr : 0 < r) :
    InBand p (r • w) where
  pos _ := mul_pos hr (hw.pos _)
  mono _ _ h := mul_lt_mul_of_pos_left (hw.mono h) hr
  ratio a b := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left (hw.ratio a b) hr

lemma InBand.eventually [Finite α] (hw : InBand p w) :
    ∀ᶠ v in 𝓝 w, InBand p v := by
  have cv (a) : Continuous (fun v : Fin n ⊕ α → ℝ => v a) := continuous_apply _
  have pos : ∀ᶠ v in 𝓝 w, ∀ a, 0 < v a :=
    eventually_all.mpr fun a => (cv a).continuousAt.eventually (lt_mem_nhds (hw.pos a))
  have mono : ∀ᶠ v in 𝓝 w, ∀ a b, a < b → v (.inl a) < v (.inl b) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun h =>
      (isOpen_lt (cv _) (cv _)).mem_nhds (hw.mono h)
  have ratio : ∀ᶠ v in 𝓝 w, ∀ a b, v (.inl a) < (p:ℝ) * v (.inl b) :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      (isOpen_lt (cv _) (continuous_const.mul (cv _))).mem_nhds (hw.ratio a b)
  filter_upwards [pos,mono,ratio] with v h i j
  exact ⟨h,fun _ _ => i _ _,j⟩

/-- Convenient small integral width. -/
def principalWidth : Fin n ⊕ α → ℕ
  | .inl i => n + i.val
  | .inr _ => 1

lemma inBand_principalWidth (hp : 1 < p) :
    InBand p (fun j : Fin n ⊕ α => principalWidth j) where
  pos := by
    rintro (i | k)
    · change 0 < ((n + i.val : ℕ):ℝ)
      exact_mod_cast (by omega : 0 < n + i.val)
    · simp [principalWidth]
  mono _ _ h := Nat.cast_lt.mpr (Nat.add_lt_add_left h n)
  ratio i j := by
    change ((n + i.val : ℕ):ℝ) < p * ((n + j.val : ℕ):ℝ)
    have : n + i.val < p * (n + j.val) :=
      lt_of_lt_of_le (by omega : n + i.val < 2 * (n+j.val))
        (Nat.mul_le_mul_right _ hp)
    exact_mod_cast this

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
