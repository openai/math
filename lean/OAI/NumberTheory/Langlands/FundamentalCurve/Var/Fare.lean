module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Green
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Badge.OneBadge
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Lip.Lip
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Calculus
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank

/-!
# Fare and prize laws
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

namespace ModeAlg

private lemma active_trans {ι κ τ : Type} [Fintype ι] [Fintype κ] (f : ι ↪ κ) (g : κ ↪ τ) :
    M.active (f.trans g) = M.entry g * M.active f := by
  unfold active
  rw [← M.mul_entry _ Prod.fst, ← M.mul_entry _ Prod.fst, ← Matrix.mul_assoc,
    mul_fromCols, M.entry_mul_entry, Matrix.mul_zero]
  rfl

private lemma hermitian_wired_refl {ι : Type} (u : ℝ) :
    (M.wired (Equiv.refl ι) u).IsHermitian := by
  classical
  have z : M.coupling (Equiv.refl ι) = 0 := by
    exact Matrix.ext fun i j => ite_eq_right (fun ⟨e, h⟩ => h e)
  have w : (M.wire (Equiv.refl ι)).IsHermitian := by
    simp [wire, fromBlocks_conjTranspose, z, Matrix.IsHermitian]
  have hz : (M.halfPass (Equiv.refl ι)).IsHermitian := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst j
      cases i with | mk k l => cases k <;> simp [halfPass]
    · simp [halfPass, h, Ne.symm h]
  exact ((w.submatrix _).add ((isHermitian_one).smul (IsSelfAdjoint.all _))).add
    (hz.smul (IsSelfAdjoint.all _))
end ModeAlg

namespace Arc
variable (D)
variable {w : Shape}

lemma sheetOver_shift (c : Loom D.P m.A) (i : m.Emb n) :
    D.L.sheetOver (shiftL i.a c) (D.L.cov n) = D.L.sheetOver c (D.cov i) := by
  simp only [Meter.sheetOver, D.L.diag_shiftL, D.L.queries_shiftL, cov,
    M.submatrix_eq_mul, conjTranspose_mul, Matrix.mul_assoc]

lemma gems_shift (f : w.pos ↪ m.A.pos) (σ : Equiv.Perm w.pos) (i : m.Emb n) :
    Meter.gems D.B (f.trans i.a) σ (D.L.cov n) = Meter.gems D.B f σ (D.cov i) := by
  simp only [Meter.gems, ModeAlg.active_trans, cov, M.submatrix_eq_mul, conjTranspose_mul,
    Matrix.mul_assoc]

lemma fare_shift (c : Loom D.P m.A) (i : m.Emb n) :
    D.L.fare (shiftL i.a c) (D.L.cov n) = D.L.fare c (D.cov i) := by
  rw [Meter.fare, D.sheetOver_shift]
  rfl

lemma total_take (c : Loom D.P m.A) (i : m.Emb n) (gn : D.Green n) :
    D.S.total (n.take (shiftL i.a c)) = D.S.total n * D.L.fare c (D.cov i) := by
  rw [D.jewel.fare _ gn, D.fare_shift]

lemma prize_shift (c : Loom D.P m.A) (f : w.pos ↪ m.A.pos) (σ : Equiv.Perm w.pos) (i : m.Emb n) :
    D.L.prize D.B (shiftL i.a c) (f.trans i.a) σ (D.L.cov n) =
      D.L.prize D.B c f σ (D.cov i) := by
  rw [Meter.prize, D.sheetOver_shift, D.gems_shift]
  simp only [Meter.prize, ModeAlg.active_trans, D.L.queries_shiftL, cov, M.submatrix_eq_mul,
    conjTranspose_mul, Matrix.neg_mul, Matrix.mul_assoc]
  rfl

lemma hermitian_sheet (c : Loom D.P A) {X : M.Sq A.pos} (hx : X.IsHermitian) :
    (D.L.sheetOver c X).IsHermitian :=
  (D.L.hermitian_diag c).sub (by simp [Matrix.IsHermitian, hx.eq, Matrix.mul_assoc])

private lemma smooth_sheet (c : Loom D.P A) (X : M.Sq A.pos) :
    ContDiffAt ℝ 1 (D.L.sheetOver c) X :=
  contDiffAt_const.sub (M.smooth_mul (M.smooth_mul contDiffAt_const contDiffAt_id) contDiffAt_const)

lemma fare_lip (c : Loom D.P A) :
    LocallyLipschitzOn {X | X.IsHermitian} (D.L.fare c) :=
  Lip.mul (Lip.const _) (Lip.comp (D.jewel.rate_lip _) (Lip.smooth (fun _ _ => smooth_sheet D c _))
    (fun _ hx => D.hermitian_sheet c hx))

lemma prize_lip (c : Loom D.P A) (f : w.pos ↪ A.pos) :
    LocallyLipschitzOn {X | X.IsHermitian} (D.L.prize D.B c f (Equiv.refl _)) := by
  unfold Meter.prize
  refine Lip.mul (Lip.const _) (Lip.comp (D.jewel.rate_lip _) (Lip.smooth ?_) ?_)
  · intro X _
    refine M.smooth_attach (contDiffAt_const.sub ?_) ?_ (smooth_sheet D c _) <;>
      exact M.smooth_mul (M.smooth_mul contDiffAt_const contDiffAt_id) contDiffAt_const
  · intro X hx
    change X.IsHermitian at hx
    exact (M.hermitian_attach ..).mpr ⟨(ModeAlg.hermitian_wired_refl _).sub
      (by simp [Matrix.IsHermitian, hx.eq, Matrix.mul_assoc]), D.hermitian_sheet _ hx⟩

lemma weight_full (c : Loom D.P m.A) (i : m.Emb n) (gn : D.Green n) (E : N) :
    Rule.weight D.S (Rule.curry c (Rule.full D.S _ E)) i =
      D.L.fare c (D.cov i) * len N E := by
  rw [Rule.weight, Rule.curry, rk_iso, Rule.full, Sb.rk_tensor, Sb.rk_top]
  rw [← Scene.total, D.total_take _ i gn]
  rw [mul_assoc, mul_div_cancel_left₀ _ (D.jewel.positive gn).ne']

abbrev select {ι : Type} (a : ι) : Shape.leaf.pos ↪ ι :=
  ⟨fun _ => a, fun _ _ _ => rfl⟩

lemma weight_mark (c : Loom D.P m.A) (i : m.Emb n) (gn : D.Green n) (a : m.A.pos) :
    Rule.weight D.S (Rule.curry c (Rule.mark D.B _ a)) i =
      D.L.prize D.B c (select a) (Equiv.refl _) (D.cov i) := by
  have h := D.jewel.prize (shiftL i.a c) .leaf ((select a).trans i.a) (Equiv.refl _)
    D.badge gn (fun _ => rfl)
  rw [Badge.one_overlay D.badge, D.prize_shift] at h
  rw [Rule.weight, Rule.curry, rk_iso, Rule.mark]
  erw [h, mul_div_cancel_left₀ _ (D.jewel.positive gn).ne']

lemma weight_curry {c : Loom D.P m.A} (T : Rule (m.take c) E) (i : m.Emb n)
    (g : D.Green (n.take (shiftL i.a c))) :
    Rule.weight D.S (Rule.curry c T) i =
      D.L.fare c (D.cov i) * T.weight D.S (i.add c) := by
  have gn := ((D.green_take _).mp g).1
  rw [Rule.weight, Rule.curry, rk_iso, Rule.weight, ← mul_div_assoc,
    div_eq_div_iff (D.jewel.positive gn).ne' (D.jewel.positive g).ne',
    D.total_take _ i gn]
  ring

lemma fare_pos {c : Loom D.P A} {X} (hc : D.L.AllSpread c)
    (hr : M.PD (M.resp X (D.L.queries c))) : 0 < D.L.fare c X := by
  rw [D.jewel.fare_spread hc hr]
  exact mul_pos (D.meter.bonuses_pos _) hr.det_pos

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
