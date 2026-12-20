module

public import OAI.NumberTheory.ShaFiniteness.Spec.Terms
import OAI.NumberTheory.ShaFiniteness.Green.Height

/-!
# Height estimates for all terms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec


open OAI.NumberTheory.RankCircuits EC

variable {E : Geo} {u : Param}

private lemma arg_height (t : Term E) {m} [NeZero m] (k : t.T.Killed m)
    (h : t.hor ∈ Algebraic E) (v : t.ver ∈ Algebraic E) (g) :
    height E (t.arg g) ≤ 2 * (height E t.ver + height E t.hor) := by
  refine (height_sub_le v ((t.T.twist_mem_algebraic _).mpr h)).trans ?_
  rw [Twist.twist, height_add_grid ((auto_mem_algebraic _).mpr h)
    (mem_grid.mpr (k _)), height_auto _ h]

namespace Catalog

variable (C : Catalog E u)

private lemma bits (i : Fin u.d) (c : ℤ) (hc : |c| ≤ u.W) :
    height E (c • C.point (.inl i)) ≤ 1 / u.D := by
  rw [height_zsmul _ (C.alg_point (.inl i))]
  grw [C.bound]
  rw [targetHeight]
  money only [hc]

private lemma vertical (j : Job u) : height E (C.fekete j).ver ≤ 1 := by
  simp only [fekete]
  refine (height_sum_le (fun i _ => (Algebraic E).zsmul_mem
    (C.alg_point (.inl i)) (j.edge i))).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun i _ => C.bits i _ ((j.valid.1 i).trans (by exact_mod_cast u.W_pos))))
      (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  money only

lemma proper {K : Amb} (h : ∀ i, C.L i ≤ K) (hg : grid u.D ≤ Defined E K) (j : Job u) (k) :
    Term.Proper u C.allArgs K k (C.terms j k) where
  ver := C.ver j h hg k
  used := C.mem_allArgs j k
  height g := by
    have : NeZero C.T.period := ⟨C.T.period_pos.ne'⟩
    refine (arg_height _ (C.killed_terms j k) (C.alg_hor j k) (C.alg_ver j k) g).trans ?_
    cases k with
    | none =>
      rw [terms, Param.allowance]
      grw [C.vertical]
      simp only [fekete]
      grw [C.bound]
      rw [targetHeight]
      money only
    | some k =>
      simp only [terms, ordinary, Param.allowance]
      rw [height_add_grid ((Algebraic E).zsmul_mem (C.alg_point _) _) (mark_grid _)]
      grw [C.bits _ _ (C.code.row k).bound]
      money only

end Catalog
end OAI.NumberTheory.ShaFiniteness.Spec
