module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.CovDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Schur
import Mathlib.Analysis.Matrix.PosDef

/-!
# Identity, compression and inflation
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

lemma eye_eq [DecidableEq ι] : M.eye ι = 1 := by
  unfold eye; congr!

lemma eye_apply [DecidableEq ι] (i j : ι) :
    M.eye ι i j = if i = j then 1 else 0 := by rw [eye_eq, one_apply]

@[simp] lemma eye_mul [Fintype ι] (F : M.Rect ι κ) : M.eye _ * F = F := by
  classical
  rw [eye_eq, Matrix.one_mul]

@[simp] lemma mul_eye [Fintype κ] (F : M.Rect ι κ) : F * M.eye _ = F := by
  classical
  rw [eye_eq, Matrix.mul_one]

@[simp] lemma conjTranspose_eye : (M.eye ι)ᴴ = M.eye ι := by
  classical
  rw [eye_eq, conjTranspose_one]

lemma hermitian_eye : (M.eye ι).IsHermitian := M.conjTranspose_eye

@[simp] lemma pd_eye : M.PD (M.eye ι) := by
  classical
  rw [eye_eq]; exact M.pd_one

@[simp] lemma psd_eye : M.PSD (M.eye ι) := M.pd_eye.psd

lemma eye_submatrix {e : κ → ι} (he : Function.Injective e) :
    (M.eye ι).submatrix e e = M.eye κ := by
  classical
  ext i j : 1
  simp [eye_apply, he.eq_iff]

lemma eye_attach : M.eye (ι ⊕ κ) = M.attach (M.eye _) 0 (M.eye _) := by
  classical
  simp [eye_eq]

lemma entry_isometry [Fintype ι] {e : κ → ι} (he : Function.Injective e) :
    (M.entry e)ᴴ * M.entry e = M.eye _ := by
  classical
  rw [eye_eq, M.entryH_mul_entry he]

lemma entry_unitary [Fintype κ] (e : κ ≃ ι) :
    M.entry e * (M.entry e)ᴴ = M.eye _ := by
  classical
  have he : (M.entry e)ᴴ = M.entry e.symm := by
    ext i j : 1
    simp [Equiv.eq_symm_apply, eq_comm, apply_ite (star)]
  rw [he, M.entry_mul_entry, eye_eq]
  simp

variable [Fintype ι]

@[simp] lemma inv_eye : M.inv (M.eye ι) = M.eye ι := by
  classical
  rw [eye_eq, inv_one]

@[simp] lemma det_eye : M.det (M.eye ι) = 1 := by
  classical
  rw [eye_eq, det_one]

variable {M} {X Y : M.Sq ι}

lemma PD.mul_inv_eye (h : M.PD X) : X * M.inv X = M.eye _ := by
  classical
  rw [h.mul_inv, eye_eq]

lemma PD.inv_mul_eye (h : M.PD X) : M.inv X * X = M.eye _ := by
  classical
  rw [h.inv_mul, eye_eq]

lemma PD.sandwich_eye [Fintype κ] (h : M.PD X) {F : M.Rect κ ι} {G : M.Rect ι κ}
    (hG : F * G = M.eye _) : M.PD (M.sandwich F X) := by
  classical
  rw [eye_eq] at hG
  exact h.sandwich hG

lemma PD.inv_strict (h : M.PD X) (h' : M.PD (Y-X)) :
    M.PD (M.inv X - M.inv Y) := by
  have t : M.PD (M.attach (M.inv X) (M.eye _) Y) := by
    rw [M.pd_attach_left]
    simpa [ModeAlg.schur, h.inv_inv, h.inv] using h'
  simpa [ModeAlg.schur] using t.schur

lemma PD.inv_anti_iff (h : M.PD X) (h' : M.PD Y) :
    M.PSD (M.inv X - M.inv Y) ↔ M.PSD (Y-X) :=
  ⟨fun t => by simpa [h.inv_inv, h'.inv_inv] using h'.inv.inv_anti t, h.inv_anti⟩

lemma PD.inv_strict_iff (h : M.PD X) (h' : M.PD Y) :
    M.PD (M.inv X - M.inv Y) ↔ M.PD (Y-X) :=
  ⟨fun t => by simpa [h.inv_inv, h'.inv_inv] using h'.inv.inv_strict t, h.inv_strict⟩

lemma PD.inv_smul (h : M.PD X) {r : ℝ} (hr : r ≠ 0) :
    M.inv (r • X) = r⁻¹ • M.inv X := by
  classical
  apply M.inv_eq_of_mul_eq_one
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hr, one_smul, h.mul_inv]

open scoped ComplexOrder in
lemma PD.det_inv (h : M.PD X) :
    M.det (M.inv X) = (M.det X)⁻¹ := by
  classical
  obtain ⟨hp, him⟩ := Complex.pos_iff.mp h.flat.det_pos
  have e : ((M.flat X).det⁻¹).re = (M.flat X).det.re⁻¹ := by
    have z : (M.flat X).det = ((M.flat X).det.re : ℂ) := by
      apply Complex.ext <;> simp [him.symm]
    conv_lhs => rw [z, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [M.det_eq, M.det_eq, M.flat_inv, det_nonsing_inv, Ring.inverse_eq_inv, e, Real.inv_rpow hp.le]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

/-!
## Extending covariance inequalities
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

open Set Filter Topology
variable [Fintype ι] {X : M.Sq ι}

/-- The order unit dominates the Hermitian unit ball, strictly. -/
lemma exists_pd_bound_unit :
    ∃ C : ℝ, 0 < C ∧ ∀ X : M.Sq ι, X.IsHermitian → ‖X‖ ≤ 1 →
      M.PD (C • M.eye _ + X) := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (M.pd_eye (ι := ι)).near
  have hp : 0 < r/2 := by positivity
  refine ⟨_, inv_pos.mpr hp, fun X hX hx => ?_⟩
  have hd : M.eye ι + (r/2) • X ∈ Metric.ball (M.eye _) r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hp.le]
    nlinarith
  have t := (h hd (M.hermitian_eye.add (hX.smul (by rfl)))).smul (inv_pos.mpr hp)
  rwa [smul_add, inv_smul_smul₀ hp.ne'] at t

lemma exists_pd_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : M.Sq ι, X.IsHermitian → X ≠ 0 →
      M.PD ((C * ‖X‖) • M.eye _ + X) := by
  obtain ⟨C, hC, h⟩ := M.exists_pd_bound_unit (ι := ι)
  refine ⟨_, hC, fun X hX hx => ?_⟩
  have hn := norm_pos_iff.mpr hx
  have hp := h (‖X‖⁻¹ • X) (hX.smul (by rfl)) (by simp [norm_smul, hx])
  simpa [smul_add, smul_smul, hx, mul_comm] using hp.smul hn

lemma eventually_pd_shift (h : X.IsHermitian) :
    ∀ᶠ r : ℝ in atTop, M.PD (X + r • M.eye _) := by
  classical
  obtain ⟨c, -, hc⟩ := M.exists_pd_shift h
  filter_upwards [eventually_ge_atTop c] with r hr
  rw [← M.eye_eq] at hc
  have t := hc.add ((M.psd_eye (ι := ι)).smul (sub_nonneg.mpr hr))
  rwa [add_assoc, ← add_smul, add_sub_cancel] at t

variable {M} [Fintype κ]

lemma PD.eventually_attach (h : M.PD X) (B : M.Rect ι κ)
    {C : M.Sq κ} (hc : C.IsHermitian) :
    ∀ᶠ r : ℝ in atTop, M.PD (M.attach X B (C + r • M.eye _)) := by
  filter_upwards [M.eventually_pd_shift
    (M.hermitian_schur (B := Bᴴ) hc h.hermitian)] with r hr
  rw [M.pd_attach_left, and_iff_right h, ModeAlg.schur, add_sub_right_comm]
  exact hr

lemma PD.eventually_upper_block {D : M.Sq (ι ⊕ κ)}
    (h : M.PD (X - D.toBlocks₁₁)) (hd : D.IsHermitian) :
    ∀ᶠ r : ℝ in atTop, M.PD (M.attach X 0 (r • M.eye _) - D) := by
  have hh : D.toBlocks₂₂.IsHermitian := hd.submatrix Sum.inr
  filter_upwards [h.eventually_attach (0 - D.toBlocks₁₂) hh.neg] with r hr
  rw [neg_add_eq_sub] at hr
  rw [← M.attach_toBlocks hd, ← M.attach_sub]
  exact hr

variable (M)

/-- Simultaneous strict upper bound with prescribed compressed value.
Compression along any column list with a left inverse. -/
lemma exists_upper [Finite τ]
    {W : M.Rect ι κ} {L : M.Rect κ ι}
    (hl : L * W = M.eye _)
    (D : τ → M.Sq ι) (hd : ∀ a, (D a).IsHermitian)
    {Y : M.Sq κ} (hy : Y.IsHermitian)
    (h : ∀ a, M.PD (Y - M.sandwich Wᴴ (D a))) :
    ∃ Z : M.Sq ι, Z.IsHermitian ∧ M.sandwich Wᴴ Z = Y ∧ ∀ a, M.PD (Z - D a) := by
  let T := fromRows L (M.eye _ - W*L)
  let R := fromCols W (M.eye _)
  have hRT : R * T = M.eye _ := by
    rw [show R * T = _ from fromCols_mul_fromRows .., M.eye_mul]
    abel
  have him : T * W = M.entry Sum.inl := by
    classical
    dsimp only [T]
    rw [fromRows_mul, hl, Matrix.sub_mul, M.eye_mul, Matrix.mul_assoc, hl, M.mul_eye,
      sub_self, M.entry_inl, M.eye_eq]
  have hevent : ∀ᶠ r : ℝ in atTop, ∀ a,
      M.PD (M.attach Y 0 (r • M.eye _) - M.sandwich Rᴴ (D a)) := by
    rw [eventually_all]
    intro a
    refine PD.eventually_upper_block ?_ (M.hermitian_sandwich _ (hd a))
    have hr : R * M.entry Sum.inl = W := by rw [M.mul_entry]; rfl
    change M.PD (Y - (M.sandwich Rᴴ (D a)).submatrix Sum.inl Sum.inl)
    rw [← M.sandwich_entryH, M.sandwich_sandwich, ← conjTranspose_mul, hr]
    exact h a
  obtain ⟨r, hr⟩ := hevent.exists
  refine ⟨M.sandwich Tᴴ (M.attach Y 0 (r • M.eye _)),
    M.hermitian_sandwich _ ((M.hermitian_attach ..).mpr
      ⟨hy, M.hermitian_eye.smul (by rfl)⟩), ?_, fun a => ?_⟩
  · rw [M.sandwich_sandwich, ← conjTranspose_mul, him, M.sandwich_entryH]
    rfl
  · have hinv : Tᴴ * Rᴴ = M.eye _ := by rw [← conjTranspose_mul, hRT, M.conjTranspose_eye]
    have ha := (hr a).sandwich_eye hinv
    rw [map_sub, M.sandwich_sandwich, hinv] at ha
    simpa [sandwich_apply] using ha

lemma compression
    {W : M.Rect ι κ} {L : M.Rect κ ι}
    (hl : L * W = M.eye _)
    {D E : M.Sq ι} (hd : D.IsHermitian) (he : E.IsHermitian)
    (h : M.sandwich Wᴴ D = M.sandwich Wᴴ E)
    {r : ℝ} (hr : 0 < r) :
    ∃ Z : M.Sq ι, M.sandwich Wᴴ Z = M.sandwich Wᴴ D + r • M.eye _ ∧
      M.PD (Z - D) ∧ M.PD (Z - E) := by
  obtain ⟨Z, -, hz, ha⟩ := M.exists_upper hl (fun b : Bool => if b then E else D)
    (by rintro (_|_) <;> simp [hd, he])
    ((M.hermitian_sandwich Wᴴ hd).add
      (M.hermitian_eye.smul (show IsSelfAdjoint r from rfl)))
    (by rintro (_|_) <;> simpa [← h] using (M.pd_eye (ι := κ)).smul hr)
  exact ⟨Z, hz, ha false, ha true⟩

variable {M}

/-- Positive amalgamation with prescribed cross block on the display. -/
lemma PD.extend_block [Fintype τ] (h : M.PD X)
    {e : κ → ι} {B : M.Rect κ τ} {C : M.Sq τ}
    (hd : M.PD (M.attach (X.submatrix e e) B C)) :
    ∃ F : M.Rect ι τ, F.submatrix e id = B ∧ M.PD (M.attach X F C) := by
  let A := X.submatrix e e
  let G := M.inv A * B
  let T := M.entry e * G
  have hA : M.PD A := hd.left
  have hAG : A * G = B := by
    dsimp only [G]
    rw [← Matrix.mul_assoc, hA.mul_inv_eye, M.eye_mul]
  have hB : (M.entry e)ᴴ * (X * T) = B := by
    dsimp only [T]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← M.submatrix_eq_mul]
    exact hAG
  refine ⟨X * T, by rw [← M.entryH_mul, hB], ?_⟩
  rw [M.pd_attach_left, and_iff_right h, ModeAlg.schur, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (M.inv X), h.inv_mul_eye, M.eye_mul]
  have eq : (X*T)ᴴ * T = Bᴴ * G := by
    calc
      _ = (X*T)ᴴ * (M.entry e * G) := rfl
      _ = _ := by
        rw [← Matrix.mul_assoc]
        congr 1
        rw [← hB]; simp
  rw [eq, show G = M.inv A * B from rfl, ← Matrix.mul_assoc]
  simpa [A, ModeAlg.schur] using hd.swap.schur

lemma PD.extend_columns [Fintype τ] (h : M.PD X)
    {e : κ → ι} {B : M.Rect κ τ}
    (hd : M.PD (X.submatrix e e - B*Bᴴ)) :
    ∃ F : M.Rect ι τ, F.submatrix e id = B ∧ M.PD (X - F*Fᴴ) := by
  have h' : M.PD (M.attach (X.submatrix e e) B (M.eye _)) := by
    simpa [M.pd_attach, ModeAlg.schur] using hd
  obtain ⟨F, hF, t⟩ := h.extend_block h'
  exact ⟨F, hF, by simpa [ModeAlg.schur] using t.schur⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

/-!
## Inflation along an isometry
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

/-- Direct sum. -/
def box {σ : Type} (F : M.Rect ι κ) (G : M.Rect τ σ) :
    M.Rect (ι ⊕ τ) (κ ⊕ σ) :=
  fromBlocks F 0 0 G

/-- Inflate X along U, with scalar s on the complement (when U is an isometry). -/
def inflate [Fintype κ] (U : M.Rect ι κ) (s : ℝ) (X : M.Sq κ) : M.Sq ι :=
  s • M.eye _ + M.sandwich U (X - s • M.eye _)

lemma box_eye : M.box (M.eye ι) (M.eye κ) = M.eye _ := by
  rw [M.eye_attach, M.attach_zero_block, box]

section box

variable {σ ρ ν : Type} (F : M.Rect ι κ) (G : M.Rect τ σ)

lemma box_adj : (M.box F G)ᴴ = M.box Fᴴ Gᴴ := by
  simp [box, fromBlocks_conjTranspose]

variable [Fintype κ] [Fintype σ]

lemma box_mul (H : M.Rect κ ρ) (K : M.Rect σ ν) :
    M.box F G * M.box H K = M.box (F*H) (G*K) := by
  simp [box, fromBlocks_multiply]

lemma box_rows (H : M.Rect κ ρ) (K : M.Rect σ ρ) :
    M.box F G * fromRows H K = fromRows (F*H) (G*K) := by
  simp [box, fromBlocks_mul_fromRows]

lemma sandwich_box (A : M.Sq κ) (B) (C : M.Sq σ) :
    M.sandwich (M.box F G) (M.attach A B C) =
      M.attach (M.sandwich F A) (F*B*Gᴴ) (M.sandwich G C) := by
  rw [sandwich_apply, M.box_adj]
  simp [box, attach, fromBlocks_multiply, sandwich_apply, Matrix.mul_assoc]

lemma inflate_attach (s : ℝ) (A : M.Sq κ) (B) (C : M.Sq σ) :
    M.inflate (M.box F G) s (M.attach A B C) =
      M.attach (M.inflate F s A) (F*B*Gᴴ) (M.inflate G s C) := by
  unfold inflate
  rw [M.eye_attach (ι := κ), ← M.attach_smul, ← M.attach_sub, M.sandwich_box,
    M.eye_attach, ← M.attach_smul, ← M.attach_add]
  simp

end box

lemma box_isometry {σ : Type} [Fintype ι] [Fintype τ]
    {F : M.Rect ι κ} {G : M.Rect τ σ} (hF : Fᴴ * F = M.eye _) (hG : Gᴴ * G = M.eye _) :
    (M.box F G)ᴴ * M.box F G = M.eye _ := by
  rw [M.box_adj, M.box_mul, hF, hG, M.box_eye]

variable [Fintype ι]

lemma inflate_eye (s : ℝ) (X : M.Sq ι) :
    M.inflate (M.eye _) s X = X := by simp [inflate, sandwich_apply]

lemma inflate_scalar {U : M.Rect κ ι} (h : U * Uᴴ = M.eye _) (s t : ℝ) :
    M.inflate U s (t • M.eye _) = t • M.eye _ := by
  rw [inflate, ← sub_smul, map_smul, sandwich_apply, M.mul_eye, h]
  module

lemma coisometry {U : M.Sq ι} (h : Uᴴ * U = M.eye _) : U * Uᴴ = M.eye _ := by
  classical
  rw [M.eye_eq] at *
  have hu := (M.isUnit_mul (show IsUnit (Uᴴ * U) by simp [h])).1
  conv_lhs => lhs; rw [← M.inv_eq_of_mul_eq_one h]
  exact M.inv_mul hu
variable {M} [Fintype κ] {X : M.Sq κ}

/-- Inflation preserves positive definiteness. -/
lemma PD.inflate (h : M.PD X) {U : M.Rect ι κ} (hU : Uᴴ * U = M.eye _) {s : ℝ} (hs : 0 < s) :
    M.PD (M.inflate U s X) := by
  let V := M.eye _ - U * Uᴴ
  have hv : V * Vᴴ = V := by
    have : Uᴴ * V = 0 := by
      unfold V
      rw [Matrix.mul_sub, M.mul_eye, ← Matrix.mul_assoc, hU, M.eye_mul, sub_self]
    rw [show Vᴴ = V by simp [V]]
    conv_lhs => lhs; unfold V
    rw [Matrix.sub_mul, M.eye_mul, Matrix.mul_assoc, this, Matrix.mul_zero, sub_zero]
  have e : fromCols U V * fromRows Uᴴ Vᴴ = M.eye _ := by
    rw [fromCols_mul_fromRows, hv]
    exact add_sub_cancel ..
  have hu := (h.attach_zero (M.pd_eye.smul (ι := ι) hs)).sandwich_eye e
  suffices M.inflate U s X = M.sandwich (fromCols U V) (M.attach X 0 (s • M.eye _)) by
    rwa [this]
  rw [sandwich_apply, M.attach_zero_block, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero, Matrix.mul_zero, add_zero,
    zero_add, Matrix.mul_smul, M.mul_eye, Matrix.smul_mul, hv, ModeAlg.inflate, map_sub, map_smul,
    sandwich_apply, sandwich_apply, M.mul_eye]
  unfold V
  module

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
