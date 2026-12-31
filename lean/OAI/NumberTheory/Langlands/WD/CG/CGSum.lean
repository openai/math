module

public import OAI.NumberTheory.Langlands.WD.CG.CGTail
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Clebsch–Gordan for strings: direct sum
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD.CG

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

open Function

theorem sum_iso {ι : Type} [Fintype ι] (X : ι → WD k W) (A : WD k W)
    (hd : A.r.dim ≤ ∑ i, (X i).r.dim)
    (he : ∀ i, ∃ f : (X i).Hom A, Injective f)
    (c : ι → k) (hi : Injective c)
    (hc : ∀ i x, (X i).N x = 0 → (X i).r.ρ (frob W) x = c i • x) :
    A.Iso (pi X) := by
  choose f hf using he
  symm
  apply (Hom.copi f).iso
  apply Hom.bijective_of_injective _ _ (by rwa [r_pi, FRep.dim_pi])
  have h := (Module.End.eigenspaces_iSupIndep (A.r.ρ (frob W))).comp hi
  rw [iSupIndep_iff_finsetSum_eq_imp_eq] at h
  have hm (x : (pi X).ker) (i : ι) :
      f i (x.val i) ∈ Module.End.eigenspace (A.r.ρ (frob W)) (c i) := by
    have hx : (pi X).N x.val = 0 := x.property
    have hxi : (X i).N (x.val i) = 0 := congrFun hx i
    rw [Module.End.mem_eigenspace_iff, ← Hom.intertwine, hc i _ hxi, map_smul]
  rw [← Hom.injective_mapKer_iff]
  intro x y hxy
  have H := congrArg Subtype.val hxy
  rw [Hom.mapKer_val, Hom.mapKer_val, Hom.copi_apply, Hom.copi_apply] at H
  apply Subtype.ext
  funext i
  exact hf i (h _ _ _ (fun j _ => ⟨hm x j, hm y j⟩) H i (Finset.mem_univ _))

theorem sum_dims (m n : ℕ) :
    (m + 1) * (n + 1) = ∑ a : Fin (min m n + 1), (m + n - 2 * a.val + 1) := by
  apply Nat.add_right_cancel (m := ∑ a : Fin (min m n + 1), 2 * a.val)
  rw [← Finset.sum_add_distrib]
  have he (a : Fin (min m n + 1)) :
      m + n - 2 * a.val + 1 + 2 * a.val = m + n + 1 := by omega
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => i), mul_comm 2,
    Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  rcases min_choice m n with h | h <;> rw [h] <;> ring

variable (k W) in
theorem cg (m n : ℕ) :
    (T k W m n).Iso (pi fun a : Fin (min m n + 1) => term k W m n a.val) := by
  refine sum_iso _ _ ?_ (fun a => injection k W m n a.val (by omega))
    (fun a => (q W : k) ^ (m + n - a.val)) ?_
    (fun a => frob_tail k W m n a.val (by omega))
  · simp only [T, S, r_tensor, FRep.dim_tensor, dim_string, FRep.dim_one,
      term, line, FRep.dim_tateWeil, mul_one, ← sum_dims, le_refl]
  · intro a b he
    beta_reduce at he
    have hq : 1 < q W := one_lt_q
    have : m + n - a.val = m + n - b.val :=
      (pow_right_strictMono₀ hq).injective (by exact_mod_cast he)
    omega

end OAI.NumberTheory.Langlands.WD.CG
