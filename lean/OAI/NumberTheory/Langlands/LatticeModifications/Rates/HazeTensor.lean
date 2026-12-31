module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Pays
public import OAI.NumberTheory.Langlands.TensorSb

import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayTensor
import OAI.NumberTheory.Langlands.FB.FBTensor
import OAI.NumberTheory.Langlands.CoreBasic

/-!
# Kernel leakage in cylinders

Transfer payment despite masks. `Pardons s K L ε`: the part of actual
kernel K in the support of samples s may not lie entirely in
ideal kernel L; ε limits the gap even when tensoring columns.
Composable and without counting samples unnecessarily.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [SemTensor C] {X Y Z : C}
variable {ι : Type*} [Fintype ι]

/-- Tensor-product kernel (union of cylinders). -/
def screens (K : Sb X) (L : Sb Y) : Sb (X ⊗ₒ Y) :=
  K.tensor ⊤ ⊔ (⊤ : Sb X).tensor L

/-- Actual K pays as well as ideal L, on support s,
up to tolerance ε per column per unit thickness. -/
structure Pardons (s : ι → Sb X) (K L : Sb X) (ε : ℝ) : Prop where
  bound : ∀ {Y : C} (r : ι → Sb Y),
    gap ((Finset.univ.sup fun i => (s i).tensor (r i)) ⊓ K.tensor ⊤) (L.tensor ⊤) ≤
      ε * ∑ i, thick (r i)

namespace Pardons

open CategoryTheory.Langlands

variable [LocalCore C] [TailTensor C]
variable {s : ι → Sb X} {K L M : Sb X} {ε ε' : ℝ}


omit [LocalCore C] [TailTensor C] in
lemma trans (h : Pardons s K L ε) (g : Pardons s L M ε') :
    Pardons s K M (ε+ε') := by
  constructor
  intro Y r
  rw [add_mul]
  refine (gap_triangle ..).trans (add_le_add ?_ (g.bound r))
  rw [gap, ← inf_assoc, inf_eq_left.mpr inf_le_left]
  exact h.bound r

omit [TailTensor C] in
lemma mono (h : Pardons s K L ε) {s' : ι → Sb X} {K' L' : Sb X}
    (hs : s' ≤ s) (hk : K' ≤ K) (hl : L ≤ L') (he : ε ≤ ε') :
    Pardons s' K' L' ε' := by
  constructor
  intro Y r
  refine le_trans ?_ ((h.bound r).trans (mul_le_mul_of_nonneg_right he
    (Finset.sum_nonneg fun i _ => thick_nonneg _)))
  exact (gap_mono_left (inf_le_inf
      (Finset.sup_mono_fun fun i _ => Sb.tensor_mono (hs i) le_rfl)
      (Sb.tensor_mono hk le_rfl)) _).trans
    (gap_anti_right (Sb.tensor_mono hl le_rfl) _)

lemma via (f : IsoA X Y)
    (h : Pardons (fun i => f.hom.push (s i)) (f.hom.push K) (f.hom.push L) ε) :
    Pardons s K L ε := by
  constructor
  intro Z r
  let F := f.hom ▷ₐ Z
  have hf : F.Monic := (f.tensor (.refl Z)).hom_monic
  rw [← hf.pull_push (L.tensor _), ← F.gap_gc]
  refine le_trans ?_ (h.bound r)
  have eq (S : Sb X) (R : Sb Z) : F.push (S.tensor R) = (f.hom.push S).tensor R := by
    rw [Sb.push_tensor, Mor.aid_push]

  simp_rw [← eq, ← push_fin_sup]
  exact gap_mono_left (le_inf (F.push_mono inf_le_left) (F.push_mono inf_le_right)) _



/-- Free passive denominator. -/
lemma protectedBy (h : Pardons s K L ε) (he : 0 ≤ ε)
    (V : Sb Y) (r : ι → Sb Y) :
    gap ((Finset.univ.sup fun i => (s i).tensor (r i)) ⊓ screens K V) (screens L V)
      ≤ ε * ∑ i, thick (r i) := by
  let F := X ◁ₐ V.proj
  obtain ⟨k, _⟩ := tLeft_rightExact X V.short.exact V.proj_epic
  have ker : F.ker = (⊤ : Sb X).tensor V := by
    rw [Sb.top_tensor]
    exact (ExactA.iff_range.mp k).symm
  have push (U : Sb X) (W : Sb Y) : F.push (U.tensor W) = U.tensor (V.proj.push W) := by
    rw [Sb.push_tensor,Mor.aid_push]
  have pull (U : Sb X) : F.pull (U.tensor ⊤) = screens U V := by
    have e := push U ⊤
    rw [Mor.push_top,V.proj_epic.range] at e
    rw [← e,Mor.pull_push,ker]
    rfl
  rw [← pull K, ← pull L, ← F.gap_gc]
  refine le_trans ?_ ((h.bound (fun i => V.proj.push (r i))).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => thick_push_le ..) he))
  simp_rw [← push, ← push_fin_sup]
  exact gap_mono_left (le_inf (F.push_mono inf_le_left) (Mor.push_le_iff.mpr inf_le_right)) _

variable [Subsingleton (Eval C)]

lemma tensor_right (h : Pardons s K L ε) (he : 0 ≤ ε) (V : Sb Y)
    {v : ι → Sb Y} {m : ℝ} (hv : ∀ i, thick (v i) ≤ m) :
    Pardons (fun i => (s i).tensor (v i)) (screens K V) (screens L V) (ε*m) := by
  constructor
  intro Z r
  rw [mul_assoc]
  have a := h.protectedBy he (V.tensor ⊤) (fun i => (v i).tensor (r i))
  refine le_trans ?_ (a.trans (mul_le_mul_of_nonneg_left ?_ he))
  · let F := (tAssoc X Y Z).hom
    have push (U : Sb X) :
        screens U (V.tensor ⊤) = F.push ((screens U V).tensor ⊤) := by
      unfold screens
      rw [Sb.sup_tensor, Mor.push_sup,Sb.assoc_push_tensor,Sb.assoc_push_tensor,
        Sb.top_tensor_top]
    rw [← (tAssoc X Y Z).hom_monic.pull_push ((screens L V).tensor ⊤), ← Mor.gap_gc,
      push L, push K]
    simp_rw [← Sb.assoc_push_tensor, ← push_fin_sup]
    exact gap_mono_left (le_inf (F.push_mono inf_le_left) (F.push_mono inf_le_right)) _
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (thick_tensor ..).trans
      (mul_le_mul_of_nonneg_right (hv i) (thick_nonneg _))

lemma tensor {v : ι → Sb Y} {K' L' : Sb Y} (h : Pardons s K L ε)
    (g : Pardons v K' L' ε') (he : 0 ≤ ε) (he' : 0 ≤ ε') {m n : ℝ}
    (hs : ∀ i, thick (s i) ≤ m) (hv : ∀ i, thick (v i) ≤ n) :
    Pardons (fun i => (s i).tensor (v i)) (screens K K') (screens L L') (ε*n + ε'*m) := by
  refine (h.tensor_right he K' hv).trans (via (tBraid X Y) ?_)
  have flip (U : Sb Y) : (tBraid X Y).hom.push (screens L U) = screens U L := by
    rw [screens,Mor.push_sup,Sb.braid_push_tensor,Sb.braid_push_tensor,sup_comm]
    rfl
  simp_rw [flip,Sb.braid_push_tensor]
  exact g.tensor_right he' L hs

/-- Any support. -/
lemma basic (hk : gap K L ≤ ε) : Pardons s K L ε := by
  constructor
  intro Y r
  let F := L.proj ▷ₐ Y
  obtain ⟨k, _⟩ := tRight_rightExact Y L.short.exact L.proj_epic
  have ker : F.ker = L.tensor ⊤ := by
    rw [Sb.tensor_top]
    exact (ExactA.iff_range.mp k).symm
  have push (U : Sb X) (V : Sb Y) : F.push (U.tensor V) = (L.proj.push U).tensor V := by
    rw [Sb.push_tensor,Mor.aid_push]
  rw [← ker, ← F.pull_bot, ← F.gap_gc,gap_eq,sup_bot_eq,Sb.rk_bot,sub_zero]
  let R := Finset.univ.sup r
  refine (rk_mono ?_).trans ((tensor_overlap_bound (L.proj.push K) R).trans
    (mul_le_mul ?_ (thick_fin_sup ..) (thick_nonneg _) ((gap_nonneg ..).trans hk)))
  · refine le_inf ((F.push_mono inf_le_right).trans (push ..).le) ?_
    refine (F.push_mono inf_le_left).trans ?_
    rw [push_fin_sup]
    exact Finset.sup_le fun i hi => (push ..).le.trans
      (Sb.tensor_mono le_top (Finset.le_sup hi))
  · have e := L.proj.gap_gc K ⊥
    rw [Mor.pull_bot,L.ker_proj,gap_eq,sup_bot_eq,Sb.rk_bot,sub_zero] at e
    exact e.le.trans hk

end Pardons
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
