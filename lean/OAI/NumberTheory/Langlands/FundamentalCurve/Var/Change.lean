module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter.Sheet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.MatrixBase

/-!
# Changing coordinates and pairing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
variable (M : ModeAlg) {ι κ ι' κ' τ σ : Type}

lemma entry_sum_map (f : ι → ι') (g : κ → κ') :
    M.entry (Sum.map f g) = M.box (M.entry f) (M.entry g) := by
  classical
  refine Matrix.ext fun i j => ?_
  cases i <;> cases j <;> simp [box]

lemma box_attach (A : M.Sq ι) (B : M.Sq κ) :
    M.box A B = M.attach A 0 B := (M.attach_zero_block ..).symm

lemma baseMatrix_submatrix (p : M.Rect ι κ) {f : ι' → ι} {g : κ' → κ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    M.baseMatrix (p.submatrix f g) =
      (M.baseMatrix p).submatrix (Sum.map f g) (Sum.map f g) := by
  rw [baseMatrix, baseMatrix, M.attach_submatrix, M.eye_submatrix hf, M.eye_submatrix hg]

variable {M} in
lemma BasePD.submatrix {p : M.Rect ι κ} (h : M.BasePD p) {f : ι' → ι} {g : κ' → κ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    M.BasePD (p.submatrix f g) := by
  rw [BasePD, M.baseMatrix_submatrix _ hf hg]
  exact h.pd.submatrix (Sum.map_injective.mpr ⟨hf, hg⟩)

variable [Fintype ι] [Fintype ι']

variable {M} in
lemma Independent.box {p : M.Rect ι κ} {e : τ → ι} (hp : M.Independent e p)
    {q : M.Rect ι' κ'} {f : σ → ι'} (hq : M.Independent f q) :
    M.Independent (Sum.map e f) (M.box p q) := by
  obtain ⟨R, hp, he⟩ := hp
  obtain ⟨S, hq, hf⟩ := hq
  refine ⟨M.box R S, ?_, ?_⟩
  · rw [M.box_mul, hp, hq, M.box_eye]
  · rw [M.entry_sum_map, M.box_mul, he, hf]
    simp [ModeAlg.box]

variable [Fintype κ] [Fintype κ']
variable (p : M.Rect ι κ) (q : M.Rect ι' κ')

lemma fullCov_submatrix (f : ι' ≃ ι) (g : κ' ≃ κ) :
    M.fullCov (p.submatrix f g) = (M.fullCov p).submatrix f f := by
  rw [fullCov, fullCov, conjTranspose_submatrix, submatrix_mul_equiv,
    ← M.eye_submatrix f.injective, ← M.inv_submatrix_equiv]
  rfl

omit [Fintype ι] [Fintype ι'] in
private lemma small_box :
    M.eye _ - M.box p q * (M.box p q)ᴴ =
      M.attach (M.eye _ - p*pᴴ) 0 (M.eye _ - q*qᴴ) := by
  rw [M.box_adj, M.box_mul, M.box_attach, M.eye_attach, ← M.attach_sub, sub_zero]

lemma basePD_box : M.BasePD (M.box p q) ↔ M.BasePD p ∧ M.BasePD q := by
  rw [M.basePD_iff, M.small_box, M.pd_attach_zero, M.basePD_iff, M.basePD_iff]

variable {M p q}

lemma BasePD.fullCov_box (hp : M.BasePD p) (hq : M.BasePD q) :
    M.fullCov (M.box p q) = M.attach (M.fullCov p) 0 (M.fullCov q) := by
  rw [fullCov, M.small_box, hp.small.inv_attach_zero hq.small]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter

open Matrix
open scoped Ac

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}
variable {A B : Shape}
variable (L : Meter M P)

variable {m n : Machine P}

lemma queries_submatrix (e : m.Emb n) :
    (L.queries n.pins).submatrix e.a e.p = L.queries m.pins := by
  change ((L.queries n.pins).submatrix id e.p).submatrix e.a id = _
  rw [L.queries_hop, ← M.entryH_mul, ← Matrix.mul_assoc,
    M.entry_isometry e.a.injective, M.eye_mul]

lemma base_hop (e : m.Emb n) (h : M.BasePD (L.queries n.pins)) :
    M.BasePD (L.queries m.pins) := by
  rw [← L.queries_submatrix e]
  exact h.submatrix e.a.injective e.p.injective

lemma fullCov_iso (e : m.Iso n) :
    (M.fullCov (L.queries n.pins)).submatrix e.a e.a =
      M.fullCov (L.queries m.pins) := by
  rw [← M.fullCov_submatrix _ e.a e.p.equiv, ← L.queries_submatrix e.emb]
  rfl

lemma base_pair :
    M.BasePD (L.queries (m.pair n).pins) ↔
      M.BasePD (L.queries m.pins) ∧ M.BasePD (L.queries n.pins) := by
  rw [L.queries_pair_machine]
  exact M.basePD_box ..

lemma fullCov_pair (hm : M.BasePD (L.queries m.pins)) (hn : M.BasePD (L.queries n.pins)) :
    M.fullCov (L.queries (m.pair n).pins) =
      M.attach (M.fullCov (L.queries m.pins)) 0 (M.fullCov (L.queries n.pins)) := by
  rw [L.queries_pair_machine]
  exact hm.fullCov_box hn

lemma base_grow (f : m.A.pos ↪ A.pos) :
    M.BasePD (L.queries (m.grow f).pins) ↔ M.BasePD (L.queries m.pins) := by
  change M.BasePD (L.queries (shiftL ..)) ↔ _
  rw [L.queries_shiftL]
  exact M.basePD_isometry (M.entry_isometry f.injective)

lemma fullCov_grow (f : m.A.pos ↪ A.pos) (h : M.BasePD (L.queries m.pins)) :
    (M.fullCov (L.queries (m.grow f).pins)).submatrix f f =
      M.fullCov (L.queries m.pins) := by
  change (M.fullCov (L.queries (shiftL ..))).submatrix _ _ = _
  rw [L.queries_shiftL]
  exact h.fullCov_entry f.injective

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter
