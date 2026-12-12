module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.DepthBasic

/-!
# Dimension on reduction

Every strict inclusion of Q_p subspaces is strict on reduction, by
taking a vector of minimal norm modulo the smaller space. This implies
that reductions have the same dimensions as the spaces themselves.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open scoped Matrix.Norms.Elementwise MatrixUltra
open Matrix Topology Filter

variable (p : Nat.Primes) {n : Type} [Fintype n] [DecidableEq n]

namespace Depth

abbrev F := ZMod p.val

variable {X Y : Matrix n n ℤ_[p]}

def valMat : Matrix n n ℤ_[p] →+* Matrix n n ℚ_[p] :=
  RingHom.mapMatrix PadicInt.Coe.ringHom

def red : Matrix n n ℤ_[p] →+* Matrix n n (F p) :=
  RingHom.mapMatrix PadicInt.toZMod

theorem norm_valMat (X : Matrix n n ℤ_[p]) : ‖valMat p X‖ ≤ 1 :=
  (Matrix.norm_le_iff zero_le_one).mpr fun _ _ => PadicInt.norm_le_one _

theorem valMat_surj {X : Matrix n n ℚ_[p]} (h : ‖X‖ ≤ 1) :
    ∃ A, valMat p A = X := by
  exact ⟨of fun i j => ⟨_, (Matrix.norm_le_iff zero_le_one).mp h i j⟩, rfl⟩


theorem red_eq_iff : red p X = red p Y ↔ ‖valMat p X - valMat p Y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← Matrix.ext_iff,
    Matrix.norm_lt_iff zero_lt_one]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  change PadicInt.toZMod ((X-Y) i j) = 0 ↔ ‖(X-Y) i j‖ < 1
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem small_iff {X : Matrix n n ℚ_[p]} : ‖X‖ < 1 ↔ ‖X‖ ≤ r p := by
  rw [Matrix.norm_lt_iff zero_lt_one, Matrix.norm_le_iff (r_pos p).le]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simpa [r, uniformizer, Padic.norm_p] using Padic.norm_lt_pow_iff_norm_le_pow_sub_one (X i j) 0

def reduction (V : Submodule ℚ_[p] (Matrix n n ℚ_[p])) :
    Submodule (F p) (Matrix n n (F p)) where
  carrier := {x | ∃ A, valMat p A ∈ V ∧ red p A = x}
  zero_mem' := ⟨0, by simp, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
    exact ⟨A+B, by rw [map_add]; exact V.add_mem hA hB, map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨A,hA,rfl⟩
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    exact ⟨c.val • A, by rw [map_nsmul]; exact nsmul_mem hA _, map_nsmul ..⟩

theorem scale_unit {X : Matrix n n ℚ_[p]} (hx : X ≠ 0) :
    ∃ c : ℚ_[p], ‖X‖ = ‖c‖ := by
  have hpos := norm_pos_iff.mpr hx
  have := lt_irrefl ‖X‖
  rw [Matrix.norm_lt_iff hpos] at this
  push Not at this
  obtain ⟨i,j,h⟩ := this
  exact ⟨X i j, h.antisymm ((Matrix.norm_le_iff hpos.le).mp le_rfl i j)⟩

variable {V W : Submodule ℚ_[p] (Matrix n n ℚ_[p])}

theorem reduction_strict (h : V < W) : reduction p V < reduction p W := by
  refine lt_of_le_not_ge ?_ ?_
  · rintro x ⟨A,hA,rfl⟩
    exact ⟨A,h.le hA,rfl⟩
  intro he
  have : ProperSpace (Matrix n n ℚ_[p]) :=
    inferInstanceAs (ProperSpace (n → n → ℚ_[p]))
  obtain ⟨X,hX,hX'⟩ := SetLike.exists_of_lt h
  obtain ⟨Y,hY,hY'⟩ := V.closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨_, V.zero_mem⟩ X
  change Y ∈ V at hY
  have hn : X - Y ≠ 0 := sub_ne_zero.mpr fun e => hX' (e ▸ hY)
  obtain ⟨c,hc⟩ := scale_unit p hn
  have hc' : c ≠ 0 := norm_pos_iff.mp (hc ▸ norm_pos_iff.mpr hn)
  obtain ⟨A,hA⟩ := valMat_surj p (X := c⁻¹ • (X-Y)) (by
    rw [norm_smul, norm_inv, hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc')])
  have hAW : valMat p A ∈ W := hA.symm ▸ W.smul_mem _ (W.sub_mem hX (h.le hY))
  obtain ⟨B,hB,hBA⟩ := he (show red p A ∈ reduction p W from ⟨A,hAW,rfl⟩)

  let Y' := Y + c • valMat p B
  have h' : Y' ∈ (V : Set _) := V.add_mem hY (V.smul_mem c hB)
  have e : X - Y' = c • (valMat p A - valMat p B) := by
    rw [smul_sub, hA, smul_inv_smul₀ hc', sub_sub]
  apply not_lt_of_ge (Metric.infDist_le_dist_of_mem (x := X) h')
  rw [hY', dist_eq_norm, dist_eq_norm, e, norm_smul, hc]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hc') ((red_eq_iff p).mp hBA.symm)

open Module

private theorem gap (h : V ≤ W) :
    finrank (F p) (reduction p V) + finrank ℚ_[p] W ≤
      finrank (F p) (reduction p W) + finrank ℚ_[p] V := by
  suffices ∀ m : ℕ, ∀ V : Submodule ℚ_[p] (Matrix n n ℚ_[p]),
      finrank ℚ_[p] W ≤ finrank ℚ_[p] V + m → V ≤ W →
      finrank (F p) (reduction p V) + finrank ℚ_[p] W ≤
        finrank (F p) (reduction p W) + finrank ℚ_[p] V from this _ V (Nat.le_add_left ..) h
  intro m
  induction m with
  | zero =>
    intro V hm h
    rw [Submodule.eq_of_le_of_finrank_le h hm]
  | succ m ih =>
    intro V hm h
    rcases h.eq_or_lt with rfl|hlt
    · exact le_rfl
    obtain ⟨X,hX,hX'⟩ := SetLike.exists_of_lt hlt
    let U := V ⊔ ℚ_[p] ∙ X
    have hd : finrank ℚ_[p] U = finrank ℚ_[p] V + 1 := Submodule.finrank_sup_span_singleton hX'
    have hU : V < U := Submodule.lt_of_le_of_finrank_lt_finrank le_sup_left (by omega)
    specialize ih U (by omega) (sup_le h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hX)))
    have := Submodule.finrank_lt_finrank_of_lt (reduction_strict p hU)
    omega

theorem finrank_reduction (V : Submodule ℚ_[p] (Matrix n n ℚ_[p])) :
    finrank (F p) (reduction p V) = finrank ℚ_[p] V := by
  have h := gap p (bot_le (a := V))
  have g := gap p (le_top (a := V))
  rw [finrank_bot] at h
  rw [finrank_top, finrank_matrix, finrank_self] at g
  have e := (reduction (n := n) p ⊤).finrank_le
  rw [finrank_matrix, finrank_self] at e
  omega

end Depth
end OAI.NumberTheory.Transcendence.MumfordTate.J
