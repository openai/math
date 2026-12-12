module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.RowMaps

/-!
# Two-way block gates for row painting

Two gates with common source and target define a gate on double columns,
controlling by a row bit. This includes gates made from diagonal scores;
the row-controlled gate needn't be tight.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open OAI.Analysis.MatrixNorm

open CAT Circuit Presentation Filter
open scoped Topology BigOperators Kronecker

universe u

variable {ι : Type} {w : ThermalScale ι} {X : ThermalReg w → Type u}

open scoped Matrix.Norms.L2Operator

namespace Switch

variable {A B C : ThermalReg w}

/-- The two-way block gate with the given matrices exists. -/
private def Pairable (g h : A ⇝ B) : Prop :=
  ∃ d : double w ◇ A ⇝ double w ◇ B, ∀ i,
    d.mat i = rowBlockDiagonal ![g.mat i, h.mat i]

private theorem pairable_self (g : A ⇝ B) : Pairable g g := by
  refine ⟨idG ⨷ g, fun i => ?_⟩
  refine (rowBlockDiagonal_const (g.mat i)).symm.trans (congrArg rowBlockDiagonal ?_)
  funext j
  fin_cases j <;> rfl

private theorem Pairable.seq {g h : A ⇝ B} {k l : B ⇝ C}
    (p : Pairable g h) (q : Pairable k l) :
    Pairable (g ⨟ k) (h ⨟ l) := by
  obtain ⟨d, hd⟩ := p
  obtain ⟨e, he⟩ := q
  refine ⟨d ⨟ e, fun i => ?_⟩
  rw [MatrixIso.mat_seq, hd, he, ← rowBlockDiagonal_mul]
  apply congrArg
  funext j
  fin_cases j <;> rfl

private def IsSmall (g : A ⇝ B) : Prop :=
  MatrixIso.Tight w.U w.temp g.mat ∧ MatrixIso.Tight w.U w.temp g.back

private theorem isSmall_id : IsSmall (idG : A ⇝ A) := by
  constructor <;>
    exact .of_norm_le (fun i => (w.temp_pos i).le) (.of_forall fun i => Matrix.l2_opNorm_one_le)

private theorem IsSmall.inv {g : A ⇝ B} (h : IsSmall g) : IsSmall (invG g) :=
  And.symm h

private theorem tight_seq {g : A ⇝ B} {h : B ⇝ C}
    (hg : MatrixIso.Tight w.U w.temp g.mat) (hh : MatrixIso.Tight w.U w.temp h.mat) :
    MatrixIso.Tight w.U w.temp (g ⨟ h).mat := by
  intro ε hε
  filter_upwards [hg _ (half_pos hε), hh _ (half_pos hε)] with i gi hi
  refine (Matrix.l2_opNorm_mul ..).trans ?_
  refine (mul_le_mul hi gi (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← add_div, add_halves]

private theorem IsSmall.seq {g : A ⇝ B} {h : B ⇝ C} (hg : IsSmall g) (hh : IsSmall h) :
    IsSmall (g ⨟ h) :=
  ⟨tight_seq hg.1 hh.1, tight_seq (g := invG h) (h := invG g) hh.2 hg.2⟩

private theorem tight_cross {g h : A ⇝ B}
    (hg : MatrixIso.Tight w.U w.temp g.mat) (hh : MatrixIso.Tight w.U w.temp h.mat) :
    MatrixIso.Tight (X := (double w ◇ A).toFrame) (Y := (double w ◇ B).toFrame)
      w.U w.temp (fun i => rowBlockDiagonal ![g.mat i, h.mat i]) := by
  intro ε hε
  filter_upwards [hg _ hε, hh _ hε] with i gi hi
  rw [l2_norm_rowBlockDiagonal]
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro j
  fin_cases j
  · exact gi
  · exact hi

private theorem cross_forward (g h : A ⇝ B) (i : ι) :
    rowBlockDiagonal ![g.mat i, h.mat i] * rowBlockDiagonal ![g.back i, h.back i] = 1 := by
  rw [← rowBlockDiagonal_mul, ← rowBlockDiagonal_one]
  apply congrArg
  funext j
  fin_cases j
  · exact g.forward i
  · exact h.forward i

private theorem pairable_small {g h : A ⇝ B} (hg : IsSmall g) (hh : IsSmall h) :
    Pairable g h :=
  ⟨⟨_, _, MatrixIso.OK.tight (cross_forward g h) (cross_forward (invG g) (invG h))
    (tight_cross hg.1 hh.1) (tight_cross (g := invG g) (h := invG h) hg.2 hh.2)⟩, fun _ => rfl⟩

private def gated (s : ∀ i, A i → ℝ) (i) (k : Fin 2 × A i) : ℝ :=
  if k.1 = 0 then s i k.2 else 0

private theorem admissible_gated {s : ∀ i, A i → ℝ}
    (h : MatrixIso.Admissible w.U A.toFrame s) :
    MatrixIso.Admissible w.U (double w ◇ A).toFrame (gated s) := by
  constructor
  · change Tendsto (fun i => 𝔼 j : Fin 2 × A i, _) _ _
    simpa [← Finset.univ_product_univ, Finset.expect_product,
      show ∀ f : Fin 2 → ℝ, (𝔼 j, f j) = 2⁻¹ * (f 0 + f 1) from fun f => by
        simp [Finset.expect, Fin.sum_univ_two, NNRat.smul_def, mul_add],
      gated] using h.center.const_mul (2⁻¹)
  · obtain ⟨C, hC⟩ := h.bdd
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i hi
    change (𝔼 j : Fin 2 × A i, _) ≤ C
    rw [← Finset.univ_product_univ, Finset.expect_product]
    refine Finset.expect_le Finset.univ_nonempty fun k _ => le_trans ?_ hi
    refine Finset.expect_le_expect fun j _ => ?_
    simp only [gated]
    split_ifs
    · exact le_rfl
    · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (s i j)

private theorem pairable_diag {s : ∀ i, A i → ℝ}
    (h : MatrixIso.Admissible w.U A.toFrame s) : Pairable (MatrixIso.dial A h) idG := by
  refine ⟨MatrixIso.dial _ (admissible_gated h), fun i => ?_⟩
  rw [MatrixIso.mat_dial, MatrixIso.mat_dial, MatrixIso.mat_idG]
  ext ⟨j, a⟩ ⟨k, b⟩
  rw [rowBlockDiagonal_apply]
  by_cases e : j = k
  · subst k
    fin_cases j <;>
      simp [MatrixIso.expDiag, Matrix.diagonal_apply, gated, Matrix.one_apply]
  · simp [e, MatrixIso.expDiag]

/-- Lifting a gate controlled on the first row block. In this lemma we only
ask that on the other block some tight gate acts. That way if the
construction temporarily visits other register types (of the right
cardinality), tight matches stack automatically there. -/
private theorem exists_small (g : A ⇝ B) :
    ∃ h, Pairable g h ∧ IsSmall h := by
  obtain ⟨M, N, hg⟩ := g
  rcases A with ⟨A⟩; rcases B with ⟨B⟩
  dsimp only at M N hg
  induction hg with
  | tight _ _ m n => exact ⟨_, pairable_self _, m, n⟩
  | diag h => exact ⟨idG, pairable_diag h, isSmall_id⟩
  | seq _ _ hp hq =>
    obtain ⟨p, pp, sp⟩ := hp
    obtain ⟨q, pq, sq⟩ := hq
    have t := pp.seq pq
    exact ⟨p ⨟ q, t, sp.seq sq⟩

private theorem pairable_id (g : A ⇝ A) : Pairable g idG := by
  obtain ⟨h, ph, sh⟩ := exists_small g
  have p := ph.seq (pairable_small isSmall_id sh.inv)
  rw [seq_id, self_seq_inv] at p
  exact p

private theorem pairable (g h : A ⇝ B) : Pairable g h := by
  have p := (pairable_id (g ⨟ invG h)).seq (pairable_self h)
  rw [Circuit.seq_assoc, inv_seq_self, seq_id, id_seq] at p
  exact p

end Switch

variable {A B : ThermalReg w}

/-- Matrix isomorphism with two diagonal blocks. -/
def door₂ (g h : A ⇝ B) : double w ◇ A ⇝ double w ◇ B :=
  (Switch.pairable g h).choose

@[simp]
theorem mat_door₂ (g h : A ⇝ B) (i) :
    (door₂ g h).mat i = rowBlockDiagonal ![g.mat i, h.mat i] :=
  (Switch.pairable g h).choose_spec _

theorem RowMaps.run_door₂ [Wires X] [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)]
    {cold : ∀ A, X A} (P : RowMaps cold)
    (g h : A ⇝ B) (x y : X A) :
    run (door₂ g h) (P.paste x y) = P.paste (run g x) (run h y) :=
  P.run_block_paste _ _ _ _ _ (.of_forall (mat_door₂ g h))

@[simp]
theorem back_door₂ (g h : A ⇝ B) (i) :
    (door₂ g h).back i = rowBlockDiagonal ![g.back i, h.back i] := by
  apply Eq.trans (Matrix.mul_one _).symm
  rw [← Switch.cross_forward g h i, ← mat_door₂,
    ← Matrix.mul_assoc, MatrixIso.backward, Matrix.one_mul]

theorem invG_door₂ (g h : A ⇝ B) :
    invG (door₂ g h) = door₂ (invG g) (invG h) :=
  MatrixIso.ext (by funext i; rw [MatrixIso.mat_invG, back_door₂, mat_door₂])

theorem door₂_self (g : A ⇝ B) : door₂ g g = idG ⨷ g := by
  apply MatrixIso.ext
  funext i
  rw [mat_door₂]
  refine Eq.trans ?_ (rowBlockDiagonal_const _)
  exact congrArg rowBlockDiagonal (funext fun j => by fin_cases j <;> rfl)

theorem seq_door₂ {C : ThermalReg w} (g h : A ⇝ B) (k l : B ⇝ C) :
    door₂ g h ⨟ door₂ k l = door₂ (g ⨟ k) (h ⨟ l) := by
  apply MatrixIso.ext
  funext i
  rw [MatrixIso.mat_seq, mat_door₂, mat_door₂, mat_door₂, ← rowBlockDiagonal_mul]
  exact congrArg rowBlockDiagonal (funext fun j => by fin_cases j <;> rfl)

namespace RowMaps

variable [Wires X] [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)]
variable {cold : ∀ A, X A} (P : RowMaps cold)

theorem paste_paste (x : Fin 2 × Fin 2 → X A) :
    P.paste (P.paste (x (0, 0)) (x (0, 1))) (P.paste (x (1, 0)) (x (1, 1))) =
      run assocG (P.paint (M := double w ◇ double w) (fun _ k => k) x) := by
  have h := P.paint_paint (M := double w) (N := double w)
    (fun _ k => k) (fun _ k => k) (fun a b => x (a, b))
  rw [P.paint_two, P.paint_two, P.paint_two] at h
  exact h

theorem run_perm_paste_paste (e : Equiv.Perm (Fin 2 × Fin 2))
    (x : Fin 2 × Fin 2 → X A) :
    run (invG assocG ⨟ MatrixIso.perm (fun _ => e) ⨷ idG ⨟ assocG)
      (P.paste (P.paste (x (0, 0)) (x (0, 1))) (P.paste (x (1, 0)) (x (1, 1)))) =
    P.paste (P.paste (x (e.symm (0, 0))) (x (e.symm (0, 1))))
      (P.paste (x (e.symm (1, 0))) (x (e.symm (1, 1)))) := by
  rw [P.paste_paste x, run_seq, run_inv, run_seq, P.run_perm_paint,
    P.paste_paste (fun j => x (e.symm j)), P.paint_comp (f := e.symm)]

end RowMaps
end OAI.NumberTheory.Transcendence.Schanuel.Leakage
