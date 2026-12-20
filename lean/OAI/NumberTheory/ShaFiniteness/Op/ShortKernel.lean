module
public import OAI.NumberTheory.ShaFiniteness.FS.RankOp
public import OAI.NumberTheory.ShaFiniteness.Op.Short
public import OAI.NumberTheory.ShaFiniteness.Op.Rat
public import OAI.NumberTheory.ShaFiniteness.Op.Inverse

/-!
# Short kernel and completion lemmas for pure operators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Op.Short
open OAI.NumberTheory.RankCircuits NSA Square Growth

set_option synthInstance.maxSize 4096

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S] [ne : Nonempty S]
variable {A : Op S K G}

theorem card_cast_pos : (0 : ℝˢ) < hcard S := by
  have f : HFinite S := inferInstance
  standardize with f ne; exact_mod_cast Nat.card_pos

@[internal] def rk (M : HMatrix S S K) : ℕˢ := ★ᵢ[S](M.rank)

omit ne in
theorem rk_matrix (A : Op S K G) : rk A.matrix = A.rawRank := by standardize; rfl

theorem op_complete (p : A.Pure) :
    ∃ (B : Op S K G) (f : IPred S),
      B.Binary ∧ B.Pure ∧ B * mask f = B ∧ IsUnit (A+B) ∧
      (mask f : Op S K G).rank + A.rank = 1 := by
  obtain ⟨M,f,bm,m,u,k⟩ :
      ∃ (M : HMatrix S S K) (f : IPred S),
        (∀ i j, M i j = 0 ∨ M i j = 1) ∧
        M * (mask f : Op S K G).matrix = M ∧
        rk (A.matrix + M) = hcard S ∧
        rk (mask f : Op S K G).matrix + A.rawRank = hcard S := by
      standardize
      classical
      obtain ⟨M,f,b,m,u,k⟩ := complete (A.map (fun a => a.coeff 1))
      refine ⟨M,f,b,?_⟩
      have e : ((Matrix.diagonal fun i => if f i then 1 else 0).map fun a : MonoidAlgebra K G =>
          a.coeff 1) = Matrix.diagonal (fun i => if f i then 1 else 0) := by
        ext; simp [Matrix.diagonal_apply]; split_ifs <;> simp [MonoidAlgebra.one_def]
      rw [e, Nat.card_eq_fintype_card]
      exact ⟨m, Matrix.rank_of_isUnit _ (Matrix.mulVec_injective_iff_isUnit.mp u), k⟩
  refine ⟨ofMatrix M, f, ?_, pure_ofMatrix _, ?_, ?_, ?_⟩
  · intro i j g; rw [coeff_ofMatrix]; split; exact bm i j; exact .inl rfl
  · rw [← (pure_mask f).ofMatrix_matrix, ←ofMatrix_mul,m]
  · rw [←p.ofMatrix_matrix, ←ofMatrix_add, (pure_ofMatrix _).isUnit_iff, ←rk_matrix,
      matrix_ofMatrix]; exact u
  · rw [rk_matrix] at k
    have st := (rank_hasSt (mask f : Op S K G)).add (rank_hasSt A)
    have e : ((mask f : Op S K G).rawRank : ℝˢ) + A.rawRank = hcard S := by
      standardize with k; exact_mod_cast k
    rw [←add_div,e,div_self card_cast_pos.ne'] at st
    exact st.unique HasSt.one

variable [NumberField K] {n : ℕˢ} [OAI.NumberTheory.ShaFiniteness.Fits S n]

@[internal] def htM (M : HMatrix S S K) : ℝˢ := ★(rowHt M)

theorem htM_bounded (h : A.Good n) : htM A.matrix ≼ (n : ℝˢ) := by
  have b := A.bdd_logHouse
  have l := A.logHouse_nonneg
  have f : HFinite S := inferInstance
  have : 0 ≤ htM A.matrix ∧ htM A.matrix ≤ hlog (hcard S) + A.logHouse := by
    standardize with b l f ne
    let := Fintype.ofFinite S
    rw [Nat.card_eq_fintype_card]
    refine ⟨rowHt_nonneg _, rowHt_le.mpr
      ⟨add_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) l, fun v i => ?_⟩⟩
    rw [Real.exp_add,Real.exp_log (by positivity)]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => b i j 1 v)
  trop [OAI.NumberTheory.ShaFiniteness.Fits.small (n := n) (S := S), h.bound]

theorem short_kernel {ε : ℝ} (he : 0 < ε) (h : A.Good n) (p : A.Pure) :
    ∃ B : Op S K G, B.Good n ∧ B.Pure ∧ A*B = 0 ∧ 1-ε ≤ A.rank + B.rank := by
  let c : ℝˢ := std (4 * HR.rad K + rdLog K / 2 + 2) + (htM A.matrix + 3) / std ε
  have cb : c ≼ (n : ℝˢ) := by
    have e : (std ε : ℝˢ)⁻¹ = std (ε⁻¹) := by standardize; rfl
    unfold c; rw [div_eq_mul_inv _ (std ε),e]
    trop [htM_bounded h, OAI.NumberTheory.ShaFiniteness.Fits.large S (n := n)]
  obtain ⟨M,cn,m,ok,b,r⟩ :
      ∃ M : HMatrix S S K, 0 ≤ c ∧ A.matrix * M = 0 ∧ ★(Square.Integral M) ∧
      ★(∀ i j (v : Arch K), ‖v (M i j)‖ ≤ Real.exp c) ∧
      std (1-ε) * (hcard S : ℝˢ) ≤ A.rawRank + (rk M : ℝˢ) := by
    have i := h.integral
    unfold c; standardize with i
    let X := A.map fun a => a.coeff 1
    have d := rdLog_nonneg K
    have f := HR.one_le_rad K
    have u := rowHt_nonneg X
    have l : 0 ≤ (rowHt X + 3) / ε := by positivity
    obtain ⟨B,k⟩ := exists_short X (4 * HR.rad K + rdLog K / 2 + 2 + (rowHt X+3)/ε)
      (fun _ _ => i _ _ _) (by linarith) (ε := ε) (by linarith) (by field_simp; nlinarith)
    rw [Nat.card_eq_fintype_card]; push_cast
    exact ⟨B,by dsimp [X] at *; linarith,k⟩
  have bd : (ofMatrix M : Op S K G).Bdd c := by
    classical
    unfold c; standardize with b
    intro i j g v
    rw [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split; exact b i j v; simp; positivity
  refine ⟨ofMatrix M, ⟨(pure_ofMatrix _).supp, ?_, ?_⟩, pure_ofMatrix _, ?_, ?_⟩
  · classical
    standardize with ok
    intro i j g
    rw [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split; exact ok i j; exact isIntegral_zero
  · trop [bd.logHouse_le cn, (ofMatrix M : Op S K G).logHouse_nonneg]
  · rw [←p.ofMatrix_matrix, ←ofMatrix_mul,m,ofMatrix_zero]
  · apply ((HasSt.of_std _).le ((rank_hasSt _).add (rank_hasSt _))).mpr
    rw [←add_div, ←rk_matrix (ofMatrix _), matrix_ofMatrix]
    exact .of_le ((le_div_iff₀ card_cast_pos).mpr r)

theorem rat_kernel {ε : ℝ} (he : 0 < ε) (h : A.Rat n) (p : A.Pure) :
    ∃ B : Op S K G, B.Rat n ∧ B.Pure ∧ A*B = 0 ∧ 1-ε ≤ A.rank + B.rank := by
  obtain ⟨x,hx,_,g⟩ := h
  obtain ⟨B,b,q,k,r⟩ := short_kernel he g ((pure_scalar x).mul p)
  refine ⟨B,b.rat,q,?_, r.trans (add_le_add ?_ le_rfl)⟩
  · replace k := congrArg (scalar x⁻¹ * ·) k
    rw [mul_zero, ←mul_assoc, ←mul_assoc, ←scalar_mul, inv_mul_cancel₀ hx,
      scalar_one, one_mul] at k
    exact k
  · exact (pure_scalar x).rank_mul_le_right p

end OAI.NumberTheory.ShaFiniteness.Op.Short
