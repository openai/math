module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.HazeTensor
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayLeak

import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayTensor
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayDeliver

/-!
# Payments after kernel

A datum relative to a prescribed additive kernel, rather than
a particular quotient map. This makes mask transfer (and leakage)
more transparent.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [SemTensor C]
variable {ι : Type*} [Fintype ι] {X Y : C}

/-- Sample-generated subobject, with retained coupons. -/
def sheetT (s : ι → Sb X) (r : ι → Sb Y) : Sb (X ⊗ₒ Y) :=
  Finset.univ.sup fun i => (s i).tensor (r i)

/-- Credits relative to a kernel, in unbundled denominator form. -/
def Credits (H : ℝ) (s : ι → Sb X) (K : Sb X) (m : ℝ) (l u : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ (B : FB C) (r r' : ι → Sb (win H B)),
  m * gap
      (Finset.univ.sup fun i => spend (u i) (r' i))
      (Finset.univ.sup fun i => spend (l i) (r i)) ≤
    gap (sheetT s r') (sheetT s r ⊔ K.tensor ⊤) +
    ε * ∑ i, (thick (r i) + thick (r' i))

variable [LocalCore C] [TailTensor C] [Subsingleton (Eval C)]
variable {H m ε δ : ℝ} {s : ι → Sb X} {K L : Sb X} {l u : ι → ℝ}

lemma tensor_kernel_win (f : Mor X Y) (hx : Killed H X) (hy : Killed H Y)
    (B : FB C) : (f ▷ₐ win H B).ker = f.ker.tensor ⊤ := by
  simpa using inf_ker_tensor_win hx hy f B ⊤

lemma tensor_pull_win (f : Mor X Y) (hx : Killed H X) (hy : Killed H Y)
    (V : Sb Y) (B : FB C) :
    (f ▷ₐ win H B).pull (V.tensor ⊤) = (f.pull V).tensor ⊤ := by
  simp only [← V.ker_proj]
  rw [← tensor_kernel_win _ hy (hy.epic V.proj_epic), ← Mor.ker_seq, ← Mor.ker_seq,
    ← tMap_seq, Mor.seq_aid, tensor_kernel_win _ hx (hy.epic V.proj_epic)]

lemma credits_pull_iff (f : Mor X Y) (hx : Killed H X) (hy : Killed H Y)
    (V : Sb Y) :
    Credits H s (f.pull V) m l u ε ↔
    Credits H (fun i => f.push (s i)) V m l u ε := by
  unfold Credits
  refine forall_congr' fun B => forall_congr' fun r => forall_congr' fun r' => ?_
  rw [← tensor_pull_win f hx hy, ← Mor.pull_sup_push, ← Mor.gap_gc]
  simp only [sheetT, push_fin_sup, Sb.push_tensor, Mor.aid_push]

lemma credits_kernel_iff (f : Mor X Y) (hx : Killed H X) (hy : Killed H Y) :
    Credits H s f.ker m l u ε ↔ Pays H (fun i => f.push (s i)) m l u ε := by
  rw [← f.pull_bot, credits_pull_iff _ hx hy]
  simp [Credits, Pays, sheetT]

omit [TauDepth C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)] in
lemma gap_leak_kernel {a b w : Sb X} (ha : a ≤ w) (hb : b ≤ w) :
    gap a (b ⊔ L) ≤ gap a (b ⊔ K) + gap (w ⊓ K) L := by
  refine (gap_triangle a (b ⊔ (w ⊓ K)) _).trans (add_le_add ?_ ?_)
  · rw [inf_comm w, ← sup_inf_assoc_of_le _ hb, gap, gap,
      inf_comm _ w, ← inf_assoc, inf_eq_left.mpr ha]
  · rw [gap_eq,sup_comm b (w ⊓ K),sup_assoc, sup_left_idem, ← gap_eq]
    exact gap_anti_right le_sup_right _

namespace Credits

omit [TailTensor C] [Subsingleton (Eval C)] in
lemma pardon (h : Credits H s L m l u ε) (hp : Pardons s K L δ) (hd : 0 ≤ δ) :
    Credits H s K m l u (δ+ε) := by
  intro B r r'
  rw [add_mul, ← add_assoc]
  refine (h B r r').trans (add_le_add ?_ le_rfl)
  let R i := r i ⊔ r' i
  have x : sheetT s r ≤ sheetT s R :=
    Finset.sup_mono_fun fun _ _ => Sb.tensor_mono le_rfl le_sup_left
  have y : sheetT s r' ≤ sheetT s R :=
    Finset.sup_mono_fun fun _ _ => Sb.tensor_mono le_rfl le_sup_right
  exact (gap_leak_kernel y x).trans (add_le_add le_rfl ((hp.bound R).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => thick_sup ..) hd)))

/-- It suffices to kill the kernel where the samples are. -/
lemma of_pays (f : Mor X Y) (hx : Killed H X)
    (h : Pays H (fun i => f.push (s i)) m l u ε)
    (hl : Finset.univ.sup s ⊓ K ≤ f.ker) :
    Credits H s K m l u ε := by
  rw [← K.ker_proj, credits_kernel_iff _ hx (hx.epic K.proj_epic),
      ← zero_add ε]
  refine h.leak hx (hx.epic K.proj_epic) f K.proj ?_
  rw [K.ker_proj]
  have z := f.push_mono hl
  rw [Mor.push_ker, le_bot_iff] at z
  rw [z,Sb.rk_bot]

lemma edit {A : FB C} {s s' : ι → Sb (win H A)} {K : Sb (win H A)}
    (h : Credits H s K m l u ε) (g : ∀ i, gap (s i) (s' i) ≤ δ)
    (g' : ∀ i, gap (s' i) (s i) ≤ δ) :
    Credits H s' K m l u (δ + ε) := by
  intro B r r'
  rw [add_mul, ← add_assoc]
  refine (h B r r').trans (add_le_add ?_ le_rfl)
  have hr := array_cost g' (B:=B) r
  have hr' := array_cost g (B:=B) r'
  change gap (sheetT s' r) (sheetT s r) ≤ _ at hr
  change gap (sheetT s r') (sheetT s' r') ≤ _ at hr'
  rw [Finset.sum_add_distrib,mul_add,add_comm (δ*_),
      ← add_assoc, add_comm (gap ..) (δ * ∑ i, thick (r' i)), add_assoc]
  refine (gap_triangle ..).trans
    (add_le_add hr' ((gap_triangle ..).trans (add_le_add le_rfl (le_trans ?_ hr))))
  rw [gap_eq, sup_assoc, sup_left_comm _ (sheetT s r), sup_idem, ← gap_eq]
  exact gap_anti_right le_sup_left _

end Credits

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
