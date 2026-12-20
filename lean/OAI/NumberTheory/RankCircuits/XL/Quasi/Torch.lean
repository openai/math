module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Basic
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Lantern
import OAI.NumberTheory.RankCircuits.XL.Quasi.Serre

/-!
# Lambert series — quasimodularity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open UpperHalfPlane CongruenceSubgroup PowerSeries Analytic

variable [Lantern] {N : ℕ} [NeZero N] {r s : ZMod N}

lemma torch_hol (hr : r ≠ 0) (hs : s ≠ 0) (i : ℕ) :
    torch N r s i 0 ∈ hol (N^2) (i+1) := by
  obtain ⟨f,hf⟩ := Lantern.form N r s hr hs i
  rw [← hf, mem_hol, Nat.cast_add, Nat.cast_one]
  -- inclusion as in OAI.NumberTheory.Transcendence.MixedTate.Modular.gamma_le_gamma1
  have h : Γ(N^2) ≤ Gamma1 (N^2) := by intro; simp only [Gamma_mem, Gamma1_mem]; tauto
  exact ⟨weaken f (Subgroup.map_mono h), shows_qExpansion f one_pos (by simp)⟩

lemma torch_qm (hr : r ≠ 0) (hs : s ≠ 0) (i j : ℕ) :
    torch N r s i j ∈ qm (N^2) (i+j+1) := by
  induction i generalizing j with
  | zero =>
    rw [torch_swap, zero_add]
    exact hol_le_qm (torch_hol hs hr _)
  | succ i ih =>
    cases j with
    | zero => exact hol_le_qm (torch_hol hr hs _)
    | succ j =>
      rw [show i+1+(j+1)+1 = i+j+1+2 by omega, show torch N r s (i+1) (j+1) =
        theta (torch N r s i j) by ext; rw [coeff_theta, coeff_torch_succ]]
      exact qm_theta (ih j)

end OAI.NumberTheory.RankCircuits.XL.Quasi
