module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayCompose
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayTensor
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.TailTensorExact
import OAI.Combinatorics.Langlands.GapSup

/-!
# Leak bounds

A payment proved after projection still holds after a different
projection ("mask") provided the paying projection leaks little:
on the sum of the active samples, the image of the mask kernel has
small rank (window length).

The estimate tensors with arbitrary columns. It uses the cylinder
overlap bound (the naive intersection formula for tensor rectangles
would not be valid here).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands Combinatorics.Langlands

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [Measured C] {X Y Z : C}

/-- Comparing projected gains. -/
theorem gap_le_plus_leak
    (f : Mor X Y) (g : Mor X Z) {s u v : Sb X}
    (hu : u ≤ s) (hv : v ≤ s) :
    gap (f.push u) (f.push v) ≤ gap (g.push u) (g.push v) + rk (f.push (s ⊓ g.ker)) := by
  refine (gap_triangle _ (f.push (v ⊔ (s ⊓ g.ker))) _).trans (add_le_add ?_ ?_)
  · refine (f.gap_push ..).trans ?_
    rw [g.gap_gc, g.pull_push, inf_comm s, ← sup_inf_assoc_of_le _ hv, gap, gap,
      inf_comm _ s, ← inf_assoc, inf_eq_left.mpr hu]
  · rw [Mor.push_sup, sup_comm, gap_sup₂_eq, gap]
    exact sub_le_self _ ((len C).sb_nonneg _)

variable [TauDepth C] [LocalCore C] [SemTensor C] [TailTensor C]
variable [Subsingleton (Eval C)]
variable {H : ℝ}

theorem rk_tensor_win (hx : Killed H X) (B : FB C) (s : Sb X) :
    rk (s.tensor (⊤ : Sb (win H B))) = rk s * len C (win 1 B) := by
  obtain ⟨e, he⟩ := scalar_eval (C := C)
  rw [rk_tensor_full, Sb.rk_eq, ← he, evlen_tensor_win _ hx,
    evlen_tensor_win _ (hx.epic s.proj_epic), ← (evlen e).sb_add_quot s, add_mul,
    add_sub_cancel_right]

/-- Kernel, even inside a cylinder, after tensoring with a whole window. -/
theorem inf_ker_tensor_win
    (hx : Killed H X) (hy : Killed H Y)
    (f : Mor X Y) (B : FB C) (s : Sb X) :
    s.tensor ⊤ ⊓ (f ▷ₐ win H B).ker = (s ⊓ f.ker).tensor ⊤ := by
  have le : (s ⊓ f.ker).tensor (⊤ : Sb (win H B)) ≤ (f ▷ₐ win H B).ker := by
    rw [← (f ▷ₐ win H B).pull_bot, ← Mor.push_le_iff, Sb.push_tensor]
    apply le_trans (Sb.tensor_mono (f.push_mono inf_le_right) le_rfl)
    rw [Mor.push_ker, Sb.bot_tensor]
  symm
  apply (len_faithful C).sb_eq (le_inf (Sb.tensor_mono inf_le_left le_rfl) le)
  have h := (len C).sb_push_add (f ▷ₐ win H B) (s.tensor ⊤)
  have k := (len C).sb_push_add f s
  rw [Sb.push_tensor, Mor.aid_push] at h
  simp only [← Sb.rk_eq, rk_tensor_win hx, rk_tensor_win hy] at *
  rw [← k, add_mul] at h
  exact (add_left_cancel h).symm

theorem tensor_leak_bound
    (hx : Killed H X) (hz : Killed H Z)
    (f : Mor X Y) (g : Mor X Z)
    (s : Sb X) {B : FB C} (r : Sb (win H B)) :
    rk ((f ▷ₐ win H B).push (s.tensor r ⊓ (g ▷ₐ win H B).ker)) ≤
      rk (f.push (s ⊓ g.ker)) * thick r := by
  refine (rk_mono ?_).trans (tensor_overlap_bound ..)
  refine le_inf ?_ ?_
  · refine ((f ▷ₐ win H B).push_mono (inf_le_inf (Sb.tensor_mono le_rfl le_top) le_rfl)).trans ?_
    rw [inf_ker_tensor_win hx hz, Sb.push_tensor, Mor.aid_push]
  · refine ((f ▷ₐ win H B).push_mono inf_le_left).trans ?_
    rw [Sb.push_tensor, Mor.aid_push]
    exact Sb.tensor_mono le_top le_rfl

variable {ι : Type*} [Fintype ι] {s : ι → Sb X}
variable {m ε tol : ℝ} {l u : ι → ℝ}

/-- Leakage at most `ε` in length. -/
theorem Pays.leak (hx : Killed H X) (hz : Killed H Z)
    (f : Mor X Y) (g : Mor X Z)
    (h : Pays H (fun i => f.push (s i)) m l u tol)
    (hε : rk (f.push (Finset.univ.sup s ⊓ g.ker)) ≤ ε) :
    Pays H (fun i => g.push (s i)) m l u (ε + tol) := by
  intro B r r'
  let R := Finset.univ.sup r ⊔ Finset.univ.sup r'
  have retain (v : ι → Sb (win H B)) (hv : Finset.univ.sup v ≤ R) :
      (Finset.univ.sup fun i => (s i).tensor (v i)) ≤ (Finset.univ.sup s).tensor R :=
    Finset.sup_le fun i hi => Sb.tensor_mono (Finset.le_sup hi) ((Finset.le_sup hi).trans hv)
  have hR : thick R ≤ ∑ i, (thick (r i) + thick (r' i)) := by
    rw [Finset.sum_add_distrib]
    exact (thick_sup ..).trans (add_le_add (thick_fin_sup ..) (thick_fin_sup ..))
  have hn : 0 ≤ ε := le_trans ((len C).sb_nonneg _) hε
  have hcompare := (gap_le_plus_leak (f ▷ₐ win H B) (g ▷ₐ win H B)
    (retain r' le_sup_right) (retain r le_sup_left)).trans (add_le_add le_rfl
      ((tensor_leak_bound hx hz ..).trans (mul_le_mul hε hR (thick_nonneg _) hn)))
  simp_rw [push_fin_sup, Sb.push_tensor, Mor.aid_push] at hcompare
  rw [add_mul, ← add_assoc]
  exact (h B r r').trans (add_le_add hcompare le_rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
