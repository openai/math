module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Comparison

/-!
# Combining arithmetic gates under a common coefficient budget

Above `Puiseux.Growth` for *p-adic Schanuel* §8 (around eq:comparison-coeff);
also used for *Arithmetic estimates*. Combining budgets by:

* pointwise maximum (common bound),
* `merge`: maximum slopes, *adding* pole allowances and offsets
  (for products),
* `dilate n`: same slopes, scale poles and offsets by n
  (so `dilate 2` is merging with self),
* `puff`: additional offset at infinity only
  (say to cover a sum or an additional integral matrix factor).

In particular through compositions of gates we can stay within
the same slopes after the first increase (`Holds.swell`),
as explained in `Puiseux.Growth`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open Puiseux Arith Real
open scoped Kronecker BigOperators

variable {J K : Type} [Field K] [NumberField K] {e : J → ℕ+}

namespace Puiseux.GrowthBudget

variable {s t : GrowthBudget K e}

@[ext]
theorem ext (hm : s.m = t.m) (hb : s.b = t.b) (hh : s.h = t.h) : s = t := by
  cases s
  cases t
  congr

instance : PartialOrder (GrowthBudget K e) where
  le s t := s.m ≤ t.m ∧ s.b ≤ t.b ∧ s.h ≤ t.h
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.trans g.2.2⟩
  le_antisymm _ _ h g := ext (h.1.antisymm g.1) (h.2.1.antisymm g.2.1) (h.2.2.antisymm g.2.2)

theorem le_iff : s ≤ t ↔ s.m ≤ t.m ∧ s.b ≤ t.b ∧ s.h ≤ t.h := Iff.rfl

instance : Zero (GrowthBudget K e) :=
  ⟨⟨0, 0, 0, le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl,
    by simp, fun _ => by simp⟩⟩

instance : OrderBot (GrowthBudget K e) where
  bot := 0
  bot_le s := ⟨s.m_nonneg, s.b_nonneg, s.h_nonneg⟩

@[simp] theorem bot_eq_zero : (⊥ : GrowthBudget K e) = 0 := rfl

@[simp] theorem zero_m : (0 : GrowthBudget K e).m = 0 := rfl
@[simp] theorem zero_b : (0 : GrowthBudget K e).b = 0 := rfl
@[simp] theorem zero_h : (0 : GrowthBudget K e).h = 0 := rfl

theorem nonneg (s : GrowthBudget K e) : 0 ≤ s := bot_le

theorem sup_sum {a b : (v : Option Nat.Primes) → (K →+* completedAt v) → ℝ}
    (aa : 0 ≤ a) (bb : 0 ≤ b)
    (ha : Summable (fun v => 𝔼 τ, a v τ)) (hb : Summable (fun v => 𝔼 τ, b v τ)) :
    Summable (fun v => 𝔼 τ, (a v τ ⊔ b v τ)) := by
  apply (ha.add hb).of_nonneg_of_le
  · exact fun v => Finset.expect_nonneg fun τ _ => (aa v τ).trans le_sup_left
  · intro v
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun τ _ =>
      sup_le (le_add_of_nonneg_right (bb v τ)) (le_add_of_nonneg_left (aa v τ))

instance : SemilatticeSup (GrowthBudget K e) where
  sup s t := {
    m := s.m ⊔ t.m
    b := s.b ⊔ t.b
    h := s.h ⊔ t.h
    m_nonneg := s.m_nonneg.trans le_sup_left
    b_nonneg v τ := (s.b_nonneg v τ).trans le_sup_left
    h_nonneg v τ := (s.h_nonneg v τ).trans le_sup_left
    b_summable := sup_sum s.b_nonneg t.b_nonneg s.b_summable t.b_summable
    h_summable j :=
      sup_sum (a := fun v τ => s.h v τ j) (b := fun v τ => t.h v τ j)
        (fun v τ => s.h_nonneg v τ j) (fun v τ => t.h_nonneg v τ j)
        (s.h_summable j) (t.h_summable j)
    }
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right, le_sup_right⟩
  sup_le _ _ _ a b := ⟨sup_le a.1 b.1, sup_le a.2.1 b.2.1, sup_le a.2.2 b.2.2⟩

variable (s t)

@[simp] theorem sup_m : (s ⊔ t).m = s.m ⊔ t.m := rfl
@[simp] theorem sup_b : (s ⊔ t).b = s.b ⊔ t.b := rfl
@[simp] theorem sup_h : (s ⊔ t).h = s.h ⊔ t.h := rfl

/-- Budget for multiplying. -/
def merge : GrowthBudget K e :=
  { s ⊔ t with
    m := s.m + t.m
    b := s.b + t.b
    m_nonneg := add_nonneg s.m_nonneg t.m_nonneg
    b_nonneg v τ := add_nonneg (s.b_nonneg ..) (t.b_nonneg ..)
    b_summable := by
      simp only [Pi.add_apply, Finset.expect_add_distrib]
      exact s.b_summable.add t.b_summable }

@[simp] theorem merge_m : (s.merge t).m = s.m + t.m := rfl
@[simp] theorem merge_b : (s.merge t).b = s.b + t.b := rfl
@[simp] theorem merge_h : (s.merge t).h = s.h ⊔ t.h := rfl

theorem merge_comm : s.merge t = t.merge s :=
  ext (add_comm ..) (add_comm ..) (sup_comm ..)

theorem merge_assoc (u : GrowthBudget K e) : (s.merge t).merge u = s.merge (t.merge u) :=
  ext (add_assoc ..) (add_assoc ..) (sup_assoc ..)

@[simp] theorem merge_zero : s.merge 0 = s :=
  ext (add_zero ..) (add_zero ..) (sup_eq_left.mpr s.h_nonneg)

@[simp] theorem zero_merge : (0 : GrowthBudget K e).merge s = s := by rw [merge_comm, merge_zero]

theorem merge_mono {s t u w : GrowthBudget K e} (a : s ≤ t) (b : u ≤ w) : s.merge u ≤ t.merge w :=
  ⟨add_le_add a.1 b.1, add_le_add a.2.1 b.2.1, sup_le_sup a.2.2 b.2.2⟩

theorem left_le_merge : s ≤ s.merge t := by simpa using merge_mono (le_refl s) t.nonneg

theorem right_le_merge : t ≤ s.merge t := by simpa using merge_mono s.nonneg (le_refl t)

/-- Budget for an n-fold product. (For n = 0 retain slopes.) -/
def dilate (n : ℕ) : GrowthBudget K e :=
  { s with
    m j := n * s.m j
    b v τ := n * s.b v τ
    m_nonneg j := mul_nonneg (Nat.cast_nonneg _) (s.m_nonneg j)
    b_nonneg v τ := mul_nonneg (Nat.cast_nonneg _) (s.b_nonneg ..)
    b_summable := by
      simp only [← Finset.mul_expect]
      exact s.b_summable.mul_left _ }

@[simp] theorem dilate_m (n : ℕ) (j) : (s.dilate n).m j = n * s.m j := rfl
@[simp] theorem dilate_b (n : ℕ) (v τ) : (s.dilate n).b v τ = n * s.b v τ := rfl
@[simp] theorem dilate_h (n : ℕ) : (s.dilate n).h = s.h := rfl

@[simp] theorem dilate_one : s.dilate 1 = s := by ext <;> simp

theorem dilate_add (n k : ℕ) : s.dilate (n+k) = (s.dilate n).merge (s.dilate k) := by
  ext <;> simp [add_mul]

theorem dilate_mul (n k : ℕ) : s.dilate (n*k) = (s.dilate k).dilate n := by
  ext <;> simp [mul_assoc]

theorem dilate_mono {s t : GrowthBudget K e} {n k : ℕ} (a : s ≤ t) (b : n ≤ k) :
    s.dilate n ≤ t.dilate k :=
  ⟨fun j => mul_le_mul (Nat.cast_le.mpr b) (a.1 j) (s.m_nonneg j) (Nat.cast_nonneg _),
   fun v τ => mul_le_mul (Nat.cast_le.mpr b) (a.2.1 v τ) (s.b_nonneg v τ) (Nat.cast_nonneg _),
   a.2.2⟩

theorem le_dilate {n : ℕ} (hn : 1 ≤ n) : s ≤ s.dilate n := by
  simpa using dilate_mono (le_refl s) hn

/-- Extra overhead at infinity. -/
def puff (c : ℝ) : GrowthBudget K e :=
  { s with
    b v τ := s.b v τ + if v = none then max c 0 else 0
    b_nonneg v τ := add_nonneg (s.b_nonneg v τ)
      (by split; exact le_max_right ..; exact le_rfl)
    b_summable := shift_sum s.b_summable _ }

@[simp] theorem puff_m (c : ℝ) : (s.puff c).m = s.m := rfl
@[simp] theorem puff_b (c : ℝ) (v τ) :
    (s.puff c).b v τ = s.b v τ + if v = none then max c 0 else 0 := rfl
@[simp] theorem puff_h (c : ℝ) : (s.puff c).h = s.h := rfl

theorem le_puff (c : ℝ) : s ≤ s.puff c :=
  ⟨le_rfl, fun _ _ => le_add_of_nonneg_right (by split; exact le_max_right ..; exact le_rfl), le_rfl⟩

theorem puff_mono {s t : GrowthBudget K e} {c d : ℝ} (a : s ≤ t) (b : c ≤ d) :
    s.puff c ≤ t.puff d :=
  ⟨a.1, fun v τ => add_le_add (a.2.1 v τ) (by split; exact max_le_max_right _ b; exact le_rfl), a.2.2⟩

variable [Fintype J]

theorem le_swell : s ≤ s.swell := by
  refine ⟨le_rfl, fun v τ => le_add_of_nonneg_right ?_, fun v τ j => le_add_of_nonneg_right ?_⟩
  · split; exact geo_nonneg _ (fun _ => one_pos); exact le_rfl
  · split <;> simp

variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  {M : Matrix X Y (Puiseux J K)}
variable {s t}

/-- Monotonicity for the raw condition, as in `Puiseux.Bulk.mono`. -/
theorem Holds.up (p : s.Holds M) (le : s ≤ t) : t.Holds M := by
  refine ⟨p.pole.mono le.1, fun v σ i => ?_⟩
  by_cases hi : coeffM M i = 0
  · simp [hi, (exp_pos _).le]
  apply (p.guard v σ i).trans
  apply exp_le_exp.mpr
  exact add_le_add (le.2.1 v σ) ((depth_mono_left e (le.2.2 v σ) (p.pole i hi)).trans
    (depth_mono_right e (t.h_nonneg v σ) (add_le_add le_rfl le.1)))

theorem Full.up (p : s.Full M) (le : s ≤ t) : t.Full M :=
  p.mono le.1 le.2.1 le.2.2

theorem ProfileBounds.up [DecidableEq X] {A : Air J K X} (p : s.ProfileBounds A) (le : s ≤ t) : t.ProfileBounds A :=
  ⟨p.1.up le, p.2.up le⟩

theorem Carries.up [DecidableEq X] {A : Air J K X} (p : s.Carries A) (le : s ≤ t) : t.Carries A :=
  ⟨p.1.up le, p.2.up le⟩

end Puiseux.GrowthBudget
end OAI.NumberTheory.Transcendence.VolumeComparison
