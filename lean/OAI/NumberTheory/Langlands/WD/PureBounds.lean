module

public import OAI.NumberTheory.Langlands.WD.PureOps
public import OAI.NumberTheory.Langlands.SizeMore

/-!
# Consequences of purity: endpoint bounds, length bounds, determinant
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W] [IsAlgClosed k]
  {A B : WD k W} {s : Scale k} {w v : ℝ}
  {x : k} {g : W}

theorem PureFor.tail (h : A.PureFor s w) (m : ℕ) :
    ((A.top m).tateWeil m).Weighs s (w + m) := by
  rw [FRep.weighs_tateWeil, Int.cast_natCast]
  convert h.top m using 1
  ring

theorem PureFor.hasNorm_r (h : A.PureFor s w) (hx : x ∈ A.r.roots g) :
    ∃ j : ℤ, s.hasNorm x ((q W : ℝ) ^ (deg g * (w - j) / 2)) := by
  obtain ⟨j, hj⟩ := A.mem_roots_iff_gr.mp hx
  exact ⟨j, h.hasNorm hj⟩

theorem PureFor.hasNorm_coinv (h : A.PureFor s w) (hx : x ∈ A.coinv.roots g) :
    ∃ m : ℕ, s.hasNorm x ((q W : ℝ) ^ (deg g * (w - m) / 2)) := by
  obtain ⟨m, hm⟩ := A.mem_roots_coinv_iff.mp hx
  exact ⟨m, (h.top m).hasNorm (A.openKer_top _) hm⟩

theorem PureFor.hasNorm_ker (h : A.PureFor s w) (hx : x ∈ A.ker.roots g) :
    ∃ m : ℕ, s.hasNorm x ((q W : ℝ) ^ (deg g * (w + m) / 2)) := by
  obtain ⟨m, hm⟩ := A.mem_roots_ker_iff.mp hx
  exact ⟨m, (h.tail m).hasNorm ((A.openKer_top _).tateWeil _) hm⟩

theorem Pure.allNormLe_coinv (h : A.Pure w) (hg : 0 ≤ deg g) (hx : x ∈ A.coinv.roots g) :
    AllNormLe x ((q W : ℝ) ^ (deg g * w / 2)) := by
  obtain ⟨m, hm⟩ := h.hasNorm_coinv hx
  apply (HasAllNorm.le hm).mono
  exact weightNorm_le.mpr
    (mul_le_mul_of_nonneg_left (by simp) (by exact_mod_cast hg))

theorem Pure.allNormLe_ker (h : A.Pure w) (hg : deg g ≤ 0) (hx : x ∈ A.ker.roots g) :
    AllNormLe x ((q W : ℝ) ^ (deg g * w / 2)) := by
  obtain ⟨m, hm⟩ := h.hasNorm_ker hx
  apply (HasAllNorm.le hm).mono
  exact weightNorm_le.mpr
    (mul_le_mul_of_nonpos_left (by simp) (Int.cast_nonpos.mpr hg))

section

variable {D : WD ℂ W} {y : ℂ}

theorem CPure.norm_coinv_le (h : D.CPure w) (hg : 0 ≤ deg g) (hy : y ∈ D.coinv.roots g) :
    ‖y‖ ≤ (q W : ℝ) ^ (deg g * w / 2) := by
  obtain ⟨m, hm⟩ := h.hasNorm_coinv hy
  refine (show ‖y‖ = _ from hm).le.trans ?_
  exact weightNorm_le.mpr
    (mul_le_mul_of_nonneg_left (by simp) (by exact_mod_cast hg))

theorem CPure.norm_ker_le (h : D.CPure w) (hg : deg g ≤ 0) (hy : y ∈ D.ker.roots g) :
    ‖y‖ ≤ (q W : ℝ) ^ (deg g * w / 2) := by
  obtain ⟨m, hm⟩ := h.hasNorm_ker hy
  refine (show ‖y‖ = _ from hm).le.trans ?_
  exact weightNorm_le.mpr
    (mul_le_mul_of_nonpos_left (by simp) (Int.cast_nonpos.mpr hg))

end

/-! ### Integrality and length bounds -/

/-- At nonnegative degree, integrality on initial positions suffices
for integrality throughout. -/
theorem isIntegral_roots_of_top (hg : 0 ≤ deg g)
    (h : ∀ m x, x ∈ (A.top m).roots g → IsIntegral ℤ x) :
    ∀ x ∈ A.r.roots g, IsIntegral ℤ x := by
  intro x hx
  obtain ⟨m, i, hi⟩ := A.mem_roots_iff_top.mp hx
  rw [FRep.roots_tateWeil, Multiset.mem_map] at hi
  obtain ⟨y, hy, rfl⟩ := hi
  refine IsIntegral.mul ?_ (h m y hy)
  lift deg g to ℕ using hg with z
  rw [← Int.natCast_mul, zpow_natCast]
  exact (isIntegral_natCast _).pow _

theorem isIntegral_roots_iff_coinv (hg : 0 ≤ deg g) :
    (∀ x ∈ A.r.roots g, IsIntegral ℤ x) ↔
      (∀ x ∈ A.coinv.roots g, IsIntegral ℤ x) :=
  ⟨fun h x hx => h x (Multiset.mem_of_le (A.roots_coinv_le _) hx),
    fun h => isIntegral_roots_of_top hg fun m x hx =>
      h x (A.mem_roots_coinv_iff.mpr ⟨m, hx⟩)⟩

namespace Pure

variable (h : A.Pure w) (hg : 0 < deg g)
  (hint : ∀ x ∈ A.r.roots g, IsIntegral ℤ x)

include h hg hint

/-- Integrality bounds the grades of a pure pair. -/
theorem grade_bound {j : ℤ} (hd : (A.gr j).dim ≠ 0) : |(j : ℝ)| ≤ w := by
  have hd' : (A.gr |j|).dim ≠ 0 := by
    rcases le_total 0 j with hj|hj
    · rwa [abs_of_nonneg hj]
    · rwa [abs_of_nonpos hj, dim_gr_neg]
  obtain ⟨x, hx⟩ := FRep.exists_mem_roots hd' g
  have hx' := Multiset.mem_of_le (A.roots_gr_le _ _) hx
  have hn : x ≠ 0 := by rintro rfl; exact A.r.zero_notMem_roots g hx'
  have hge := one_le_weightNorm.mp ((h.hasAllNorm hx).one_le (hint x hx') hn)
  rw [Int.cast_abs] at hge
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hge (by exact_mod_cast hg))

theorem length_bound {m : ℕ} (hd : (A.top m).dim ≠ 0) : (m : ℝ) ≤ w := by
  have hd' := lt_of_lt_of_le (Nat.pos_of_ne_zero hd) (A.embeds_top m).dim_le
  simpa using h.grade_bound hg hint hd'.ne'

theorem N_pow_eq_zero {n : ℕ} (hw : w < n) : A.N ^ n = 0 := by
  rw [N_pow_eq_zero_iff]
  intro m hm
  by_contra! hd
  exact hw.not_ge (le_trans (by exact_mod_cast hm) (h.length_bound hg hint hd))

theorem nonneg (hd : A.r.dim ≠ 0) : 0 ≤ w := by
  obtain ⟨m, hm⟩ := exists_top hd
  exact (Nat.cast_nonneg m).trans (h.length_bound hg hint hm)

end Pure

/-! ### Determinant -/

/-- Determinant of a pure pair: the monodromy grade shifts cancel by symmetry. -/
theorem PureFor.det (h : A.PureFor s w) (g : W) :
    s.hasNorm (A.r.det g) (weightNorm W (A.r.dim * (deg g * w))) := by
  let S := Finset.Ioo (-(A.r.dim : ℤ)) (A.r.dim : ℤ)
  have hS : ∀ j ∈ S, -j ∈ S := by
    simp only [S, Finset.mem_Ioo]; intro j; omega
  have hd : (A.r.dim : ℝ) = ∑ j ∈ S, ((A.gr j).dim : ℝ) := by
    rw [← Nat.cast_sum]
    exact congrArg _ (by
      simpa only [S, Multiset.card_sum, FRep.card_roots] using
        congrArg Multiset.card (A.roots_eq_gr A.N_pow_dim g))
  have hz : (∑ j ∈ S, ((A.gr j).dim : ℝ) * (deg g * j)) = 0 := by
    apply eq_zero_of_neg_eq
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' _ _ hS hS (by simp) (by simp) ?_
    intro j _
    rw [dim_gr_neg, Int.cast_neg, mul_neg, mul_neg]
  have he : (A.r.dim : ℝ) * (deg g * w) =
      ∑ j ∈ S, ((A.gr j).dim : ℝ) * (deg g * (w - j)) := by
    simp only [hd, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, hz, sub_zero]
  rw [he, weightNorm_sum, ← FRep.prod_roots, A.roots_eq_gr A.N_pow_dim, Multiset.prod_sum]
  simp only [FRep.prod_roots]
  exact s.prod fun j _ => (h j).det (A.openKer_gr _) g

end OAI.NumberTheory.Langlands.WD
