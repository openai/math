module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Digit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

open Pane
variable {K : Type} [Field K] [NumberField K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
variable {ι : Type} [Fintype ι]

def ceilDepth (P : WPrism ν J) (x : ℝ) := ⌈x/P.μ⌉₊

lemma ceilDepth_le {x : ℝ} {n} : P.ceilDepth x ≤ n ↔ x ≤ n * P.μ := by
  rw [ceilDepth, Nat.ceil_le, div_le_iff₀ P.μ_pos]

lemma ceilDepth_fit (P : WPrism ν J) (x) : x ≤ P.ceilDepth x * P.μ :=
  ceilDepth_le.mp le_rfl

lemma ceilDepth_over {x : ℝ} (hx : 0 ≤ x) :
    P.ceilDepth x * P.μ ≤ x + P.μ := by
  rw [← sub_le_iff_le_add, ← sub_one_mul, ← le_div_iff₀ P.μ_pos]
  exact sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (div_nonneg hx P.μ_pos.le)).le

namespace Mesh
variable (g : Mesh p)

def depth (P : WPrism ν J) (h : ℝ) (i) := P.ceilDepth ((g.cell i).b*h)

lemma depth_fit (P : WPrism ν J) (h : ℝ) (i) :
    (g.cell i).b*h ≤ g.depth P h i * P.μ := P.ceilDepth_fit _

lemma weighted_depth (P : WPrism ν J) {h : ℝ} (hs : 0 ≤ h) (i) :
    (g.cell i).ell * h ≤ (g.cell i).mu * (g.depth P h i * P.μ) := by
  refine (mul_le_mul_of_nonneg_right (g.cell_upper i) hs).trans ?_
  rw [mul_comm (g.cell i).b, mul_assoc]
  exact mul_le_mul_of_nonneg_left (g.depth_fit ..) (g.cell i).mu_pos.le


lemma weighted_upper (P : WPrism ν J) {h : ℝ} (hs : 0 ≤ h) (i) :
    (g.cell i).mu * (g.depth P h i * P.μ) ≤
      (g.cell i).ell * (h*(1+g.err)) + (g.cell i).mu * P.μ := by
  refine (mul_le_mul_of_nonneg_left (ceilDepth_over (mul_nonneg (g.cell i).pos'.le hs))
    (g.cell i).mu_pos.le).trans ?_
  rw [mul_add, add_le_add_iff_right, ← mul_assoc, mul_comm (g.cell i).mu]
  exact (mul_le_mul_of_nonneg_right (g.cell_over i) hs).trans (by apply le_of_eq; ring)

lemma depth_total (P : WPrism ν J) {h : ℝ} (hs : 0 ≤ h) :
    ∑ i, (g.cell i).mu * (g.depth P h i * P.μ) ≤ ell p * (h*(1+g.err)) + P.μ := by
  refine (Finset.sum_le_sum (fun i _ => g.weighted_upper P hs i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, g.shell_ell, ← Finset.sum_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left P.μ_pos.le g.shell_mu)

def scanner (P : WPrism ν J) (E : Frame S) (k : ℕ) (h : ℝ) : Scanner g P S :=
  ⟨E,k,g.depth P h⟩

lemma scanner_fits (P : WPrism ν J) (E : Frame S) (k : ℕ) (h : ℝ) :
    (g.scanner P E k h).Fits h := fun i => g.depth_fit P h i

end Mesh


namespace Scanner
variable {g : Mesh p} (M : Scanner g P S)

lemma total (ι : Type) [Finite ι] :
    ∑ i, (g.cell i).mu * P.len (M.floor ι i) ⊤ =
    Nat.card ι * M.k * ∑ i, (g.cell i).mu * (M.d i * P.μ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show M.floor ι i = (M.pane i).floor ι from rfl,
    P.len_pow ((M.pane i).rix_floor _)]
  simp only [pane,Nat.cast_mul]; ring

end Scanner
end OAI.NumberTheory.RankCircuits.WPrism
