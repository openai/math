module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.GrowthBudget
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Convolution

/-!
# Global coefficient budget under products of gates

Via foundational convolution API. See also `CompatibleLocalPrices.GrowthBudget`.

Not TR.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open Puiseux Arith Real
open scoped Kronecker BigOperators

variable {J K : Type} [Field K] [NumberField K] {e : J → ℕ+}

namespace Puiseux.GrowthBudget

variable {s t : GrowthBudget K e}

variable [Fintype J]
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  {M : Matrix X Y (Puiseux J K)}

private theorem upSlope (p : s.Full M) (h : s.h ≤ t.h) (v σ) :
    Bulk e s.m v σ (s.b v σ) (t.h v σ) M :=
  (p.bulk v σ).mono p.pole le_rfl le_rfl (h v σ) (t.h_nonneg v σ)

theorem Full.mul {N : Matrix Y Z (Puiseux J K)} (p : s.Full M) (q : t.Full N) :
    (s.merge t).Full (M * N) :=
  ⟨p.pole.mul q.pole, fun v σ =>
    (upSlope (t := s.merge t) p le_sup_left v σ).mul
    (upSlope (t := s.merge t) q le_sup_right v σ)⟩

theorem Full.kron {N : Matrix Z W (Puiseux J K)} (p : s.Full M) (q : t.Full N) :
    (s.merge t).Full (M ⊗ₖ N) :=
  ⟨p.pole.kron q.pole, fun v σ =>
    (upSlope (t := s.merge t) p le_sup_left v σ).kron
    (upSlope (t := s.merge t) q le_sup_right v σ)⟩

theorem full_C {A : Matrix X Y K}
    (hc : ∀ v (σ : K →+* completedAt v), opNorm v (A.map σ) ≤ exp (s.b v σ)) :
    s.Full (A.map HahnSeries.C) :=
  ⟨(pole_C A).mono s.m_nonneg, fun v σ =>
    (bulk_C (h := s.h v σ) (hc v σ)).mono (pole_C A)
      s.m_nonneg le_rfl le_rfl (s.h_nonneg v σ)⟩

variable (s)

theorem full_zero : s.Full (0 : Matrix X Y (Puiseux J K)) := by
  simpa using full_C (A := (0 : Matrix X Y K)) (s := s)
    (by simp [(exp_pos _).le])

theorem full_pmat [DecidableEq X] (d : X ≃ Y) :
    s.Full (d.pmat (Puiseux J K)) := by
  rw [← d.pmat_map (HahnSeries.C : K →+* Puiseux J K)]
  apply full_C
  intro v σ
  rw [Equiv.pmat_map]
  have re :
      d.pmat (completedAt v) = Matrix.reindex d (Equiv.refl X) 1 := by
    rw [Equiv.reindex_pmat]
    simp
  rw [re, opNorm_reindex]
  exact opNorm_one_le v |>.trans (one_le_exp (s.b_nonneg ..))

theorem full_one [DecidableEq X] :
    s.Full (1 : Matrix X X (Puiseux J K)) := by
  simpa only [Equiv.pmat_refl] using s.full_pmat (Equiv.refl X)

theorem carries_glPerm [DecidableEq X] (d : X ≃ X) :
    s.Carries (glPerm _ d) :=
  ⟨s.full_pmat _, s.full_pmat _⟩

theorem carries_one [DecidableEq X] : s.Carries (1 : Air J K X) :=
  ⟨s.full_one, s.full_one⟩

variable {s}

theorem Full.reindex (p : s.Full M) (d : X ≃ Z) (f : Y ≃ W) :
    s.Full (Matrix.reindex d f M) := by
  classical
  rw [Equiv.reindex_pmat]
  simpa only [merge_zero, zero_merge] using
    ((full_pmat 0 d).mul p).mul (full_pmat 0 f.symm)

variable [DecidableEq X] [DecidableEq Y] {A A' : Air J K X} {B : Air J K Y}

theorem Carries.mul (p : s.Carries A) (q : t.Carries A') :
    (s.merge t).Carries (A * A') :=
  ⟨p.1.mul q.1, (q.2.mul p.2).up (merge_comm ..).le⟩

theorem Carries.kron (p : s.Carries A) (q : t.Carries B) :
    (s.merge t).Carries (Groups.glTens (A, B)) :=
  ⟨p.1.kron q.1, p.2.kron q.2⟩

theorem Carries.reindex (p : s.Carries A) (d : X ≃ Y) :
    s.Carries (Groups.glReindex d A) :=
  ⟨p.1.reindex d d, p.2.reindex d d⟩

end Puiseux.GrowthBudget

namespace Script

open OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable [Fintype J] {ι : Type} {X : Reg ι} {G : Reg ι → Type*}

/-- Combining at most `n` arithmetic gates, each with budget `s`, yields
a gate with budget `s.dilate n`, i.e., `n`-fold pole allowances and offsets
but **no change in slopes**. -/
theorem carries_denote (i : ι) (f : ∀ X, G X → Air J K (X i)) {s : GrowthBudget K e}
    {a : Script G X} (p : a.All (fun Y g => s.Carries (f Y g))) {n : ℕ}
    (hn : a.gates.length ≤ n) :
    (s.dilate n).Carries (a.denote i f) := by
  refine GrowthBudget.Carries.up ?_ (GrowthBudget.dilate_mono le_rfl hn)
  clear hn
  induction a with
  | leaf => rw [gates, List.length_singleton, GrowthBudget.dilate_one]; exact p
  | perm => exact GrowthBudget.carries_glPerm _ _
  | seq _ _ x y =>
    rw [gates, List.length_append, GrowthBudget.dilate_add, GrowthBudget.merge_comm]
    exact (y p.2).mul (x p.1)
  | tensor _ _ x y =>
    rw [gates, List.length_append, GrowthBudget.dilate_add]
    exact (x p.1).kron (y p.2)
  | reindex _ _ x => exact (x p).reindex _

theorem carries_fleet {i : ι} {s : GrowthBudget K e} {a : Script (Fleet J K) X}
    (p : a.All (fun _ g => s.Carries (g i))) {n : ℕ} (hn : a.gates.length ≤ n) :
    (s.dilate n).Carries (a.fleet i) :=
  carries_denote i (fun _ g => g i) p hn

theorem carries_fleet_depth {i : ι} {s : GrowthBudget K e} {a : Script (Fleet J K) X}
    (p : a.All (fun _ g => s.Carries (g i))) {n : ℕ} (hn : a.depth ≤ n) :
    (s.dilate (2^n)).Carries (a.fleet i) :=
  carries_fleet p (a.length_gates_le.trans (Nat.pow_le_pow_right (by decide) hn))

end Script

end OAI.NumberTheory.Transcendence.VolumeComparison
