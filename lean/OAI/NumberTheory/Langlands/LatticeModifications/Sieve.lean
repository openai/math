module
public import OAI.NumberTheory.Langlands.LatticeModifications.Ops

/-!
# Sieve by contributions

Even when kernels shrink upon coarse testing, the assembled kernel
on the whole region is approached in aggregate by the individual
stage kernels. Conversely this detects it.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Filter Topology

variable {C : Ac} [Abel C] [Measured C] {V X : C}

private theorem gapKer (f : Mor V X) : gap ⊤ f.ker = (len C).rk f := by
  rw [← Mor.pull_bot, ← Mor.gap_gc, Mor.push_top, gap, inf_bot_eq, Sb.rk_bot, sub_zero]
  rfl

theorem colength (S : Sb V) : gap ⊤ S = len C S.quot := by
  calc
    _ = gap ⊤ S.proj.ker := by rw [Sb.ker_proj]
    _ = _ := by rw [gapKer, Length.rk_epic _ S.proj_epic]

private theorem gapKer_add (f g : Mor V X) (S : Sb V) :
    gap S (f + g).ker ≤ gap S f.ker + gap S g.ker := by
  have he : f.ker ⊓ g.ker ≤ (f + g).ker := by
    rintro x ⟨hx,hx'⟩
    rw [Mor.mem_ker,Mor.add_apply,Mor.mem_ker.mp hx,Mor.mem_ker.mp hx',add_zero]
  apply (gap_anti_right he S).trans
  have ht := gap_sup_add_gap_inf S S f.ker g.ker
  rw [inf_idem] at ht
  exact (le_add_of_nonneg_left (gap_nonneg ..)).trans ht

variable {A : Type*} [GeneralizedBooleanAlgebra A]
  {Ω : A} {K : A → Sb V} {μ : A → ℝ} {b : A → Mor V X}

theorem Contrib.gap_est (h : Contrib Ω K b) (S : Sb V) {a : A} (p : Finpartition a) :
    gap S (b a).ker ≤ ∑ i ∈ p.parts, gap S (K i) := by
  rw [← h.add.sum_parts p]
  classical
  generalize p.parts = U
  induction U using Finset.induction_on with
  | empty => simp
  | insert i _ hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (gapKer_add ..).trans (add_le_add (gap_anti_right (h.kill i) S) ih)

theorem Contrib.killed (h : Contrib Ω K b) (k : MaskBound K μ) {S : Sb V} {a : A}
    (hs : ∀ r < μ a, ∃ p : Finpartition a,
      r < ∑ i ∈ p.parts, gap ⊤ (S ⊔ K i)) :
    S ≤ (b a).ker := by
  rw [← gap_nonpos]
  by_contra! he
  obtain ⟨p,hp⟩ := hs _ (sub_lt_self (μ a) he)
  apply hp.not_ge
  rw [le_sub_iff_add_le]
  apply (add_le_add le_rfl (h.gap_est S p)).trans
  rw [← Finset.sum_add_distrib, ← k.mass.sum_parts p]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [gap_eq,gap_eq,top_sup_eq,sub_add_sub_cancel,← top_sup_eq (a:=K i),← gap_eq,colength]
  exact k.bound _

namespace Assembly
variable [LengthComplete C] (h : Assembly Ω K μ b)
include h

theorem ker_total (i : A) : (b Ω).ker ≤ (b i).ker := by
  simpa only [h.seq_projector, inf_comm i Ω,h.supp] using (b Ω).ker_le_seq (projector b i)

theorem gap_killed {S : Sb V} (hs : S ≤ (b Ω).ker) :
    Tendsto (fun p : Finpartition Ω => ∑ i ∈ p.parts, gap S (K i)) atBot (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.separate
    (fun _ => Finset.sum_nonneg fun _ _ => gap_nonneg ..) ?_
  intro p
  refine Finset.sum_le_sum fun i _ => ?_
  apply (gap_mono_left (hs.trans (h.ker_total i)) _).trans
  rw [le_sub_iff_add_le', ← gapKer,gap,gap,top_inf_eq,inf_eq_right.mpr (h.kill i),
    sub_add_sub_cancel]
  simpa [gap] using (colength (K i)).le.trans (h.bound i)

end Assembly
end OAI.NumberTheory.Langlands.LatticeModifications
