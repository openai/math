module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFlag
import Mathlib.Analysis.Matrix.PosDef

/-!
# Diagonal frames for polarized Hodge flags

A frame presents the filtration by coordinate cutoffs and the pairing
by a diagonal matrix with prescribed signs. Each positive Hodge flag
admits such a frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix MumfordTate MumfordTate.Spec MumfordTate.Spec.Pairing
open scoped ComplexOrder

variable {n : Type}

/-- Standard filtration: vector coordinates below the cutoff vanish. -/
def standardFiltration (p : n → ℤ) : Filtration n :=
  fun r =>
    { carrier := {x | ∀ i, p i < r → x i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hx hy i hi => by rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
      smul_mem' := fun a _ hx i hi => by rw [Pi.smul_apply, hx i hi, smul_zero] }

variable [DecidableEq n]

/-- Standard polarization. -/
def standardPairingMatrix (p : n → ℤ) : Mat n := diagonal fun i => (-1)^p i

variable [Fintype n]

/-- A frame whose columns have degrees `p` and realize the standard polarization. -/
structure PolarizedFlagFrame (B : Pairing n) (F : Filtration n) (p : n → ℤ) (S : Mat n) : Prop where
  isUnit : IsUnit S
  step (i : n) : p i ∈ B.steps
  push : Spec.push S (standardFiltration p) = F
  diag : Sᴴ * B.Q * S = standardPairingMatrix p

namespace PolarizedFlagFrame

variable {B : Pairing n} {F G : Filtration n} {p : n → ℤ} {S T : Mat n} {r : ℤ} {x : n → ℂ}

omit [DecidableEq n] [Fintype n] in
lemma mem_standardFiltration : x ∈ standardFiltration p r ↔ ∀ i, p i < r → x i = 0 := .rfl

omit [Fintype n] in
lemma single_mem_standardFiltration (i : n) (hi : r ≤ p i) :
    (Pi.single i 1 : n → ℂ) ∈ standardFiltration p r := by
  intro j hj
  exact Pi.single_eq_of_ne (by rintro rfl; omega) _

lemma standardPairingMatrix_sq (p : n → ℤ) : standardPairingMatrix p * standardPairingMatrix p = 1 := by
  unfold standardPairingMatrix
  rw [diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal <| funext fun i => by rw [← mul_zpow]; simp

omit [Fintype n] in
lemma isHermitian_standardPairingMatrix (p : n → ℤ) : (standardPairingMatrix p).IsHermitian := by
  simp [standardPairingMatrix, IsHermitian]

section

variable (h : PolarizedFlagFrame B F p S)
include h

lemma mem : (S *ᵥ x) ∈ F r ↔ x ∈ standardFiltration p r := by
  rw [← h.push, mulVec_mem_push_iff h.isUnit]

lemma pairing (x y : n → ℂ) :
    B.model.h (S *ᵥ x) (S *ᵥ y) = star x ⬝ᵥ standardPairingMatrix p *ᵥ y := by
  rw [model_h, adjoint_dot, mulVec_mulVec, mulVec_mulVec, h.diag]

lemma positive : B.Positive F where
  anti r s e v := by
    obtain ⟨x, rfl⟩ := mat_surj h.isUnit v
    rw [h.mem, h.mem]
    exact fun hx i hi => hx i (hi.trans_le e)
  top := by
    refine top_unique fun v _ => ?_
    obtain ⟨x, rfl⟩ := mat_surj h.isUnit v
    rw [h.mem]
    exact fun i hi => absurd hi (not_lt_of_ge (Finset.mem_Icc.mp (h.step i)).1)
  bot := by
    refine bot_unique fun v => ?_
    obtain ⟨x, rfl⟩ := mat_surj h.isUnit v
    rw [h.mem]
    intro hx
    have hx0 : x = 0 := funext fun i =>
      hx i (lt_of_le_of_lt (Finset.mem_Icc.mp (h.step i)).2 (lt_add_one _))
    simp [hx0]
  pos r v hv hn hort := by
    obtain ⟨x, rfl⟩ := mat_surj h.isUnit v
    rw [h.mem] at hv
    have hx : x ≠ 0 := fun e => hn (by rw [e, mulVec_zero])
    have hi (i : n) (hir : r < p i) : x i = 0 := by
      have ho := hort _ (h.mem.mpr (single_mem_standardFiltration i (by omega)))
      rw [h.pairing] at ho
      have ne : (-1 : ℂ) ^ p i ≠ 0 := by simp [zpow_ne_zero]
      simpa [standardPairingMatrix, mulVec_diagonal, ne] using ho
    have he : standardPairingMatrix p *ᵥ x = ((-1 : ℂ)^r) • x := by
      ext i
      simp only [standardPairingMatrix, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      rcases lt_trichotomy (p i) r with a|a|a
      · simp [hv i a]
      · rw [a]
      · simp [hi i a]
    rw [h.pairing, he, dotProduct_smul, smul_eq_mul, ← Complex.re_ofReal_mul]
    push_cast
    rw [← mul_assoc, ← mul_zpow]
    simpa using Complex.pos_iff.mp (Matrix.PosDef.one.dotProduct_mulVec_pos hx) |>.1

lemma grade (i : n) : S *ᵥ Pi.single i 1 ∈ h.positive.flag.grade (p i) := by
  refine ⟨h.mem.mpr (single_mem_standardFiltration i le_rfl), ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := mat_surj h.isUnit y
  have xi := h.mem.mp hy i (by omega)
  rw [h.pairing]
  simp [standardPairingMatrix, xi]

lemma move {g : Mat n} (hg : B.Isom g) :
    PolarizedFlagFrame B (Spec.push g F) p (g * S) where
  isUnit := hg.isUnit.mul h.isUnit
  step := h.step
  push := by rw [push_mul, h.push]
  diag := by
    rw [conjTranspose_mul, mul_assoc Sᴴ, mul_assoc Sᴴ, ← mul_assoc (_ * _), hg]
    exact (mul_assoc _ _ _).symm.trans h.diag

lemma isom (h' : PolarizedFlagFrame B G p T) : B.Isom (S * T⁻¹) := by
  have e := h.diag.trans h'.diag.symm
  unfold Isom
  rw [conjTranspose_mul, mul_assoc (T⁻¹)ᴴ, mul_assoc (T⁻¹)ᴴ, ← mul_assoc (_ * _),
      e, mul_assoc (_ * _) T, mat_mul_inv h'.isUnit, mul_one, ← mul_assoc,
      ← conjTranspose_mul, mat_mul_inv h'.isUnit, conjTranspose_one, one_mul]

lemma transport (h' : PolarizedFlagFrame B G p T) : Spec.push (S * T⁻¹) G = F := by
  rw [← h'.push, ← push_mul, mul_assoc, mat_inv_mul h'.isUnit, mul_one, h.push]

end

-- Helpers when columns have pure grade.
section

variable (hf : B.Positive F)
    (hc : ∀ i : n, S *ᵥ Pi.single i 1 ∈ hf.flag.grade (p i))

include hc

lemma C_grade : B.C F * S = S * standardPairingMatrix p := by
  apply ext_of_mulVec_single
  intro i
  have e : standardPairingMatrix p *ᵥ Pi.single i 1 = ((-1 : ℂ) ^ p i) • Pi.single i (1 : ℂ) := by
    funext j
    simp only [standardPairingMatrix, mulVec_diagonal, Pi.single_apply, Pi.smul_apply]
    split
    · subst j; simp
    · simp
  have g := (hf.proj_gr _).fix _ (hc i)
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_smul]
  nth_rw 1 [← g]
  rw [mulVec_mulVec, hf.C_mul_gr, smul_mulVec, g]

lemma metric_grade :
    Sᴴ * B.H F * S = 1 ↔ Sᴴ * B.Q * S = standardPairingMatrix p := by
  rw [H, mul_assoc, mul_assoc, C_grade hf hc]
  simp only [← mul_assoc]
  constructor
  · intro h
    simpa only [mul_assoc, standardPairingMatrix_sq, mul_one, one_mul] using congrArg (· * standardPairingMatrix p) h
  · intro h; rw [h, standardPairingMatrix_sq]

lemma P_columns (r : ℤ) :
    B.P F r * S = S * diagonal (fun i => if r ≤ p i then 1 else 0) := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, hf.P_grade (hc i)]
  funext j
  split <;> simp_all

lemma push_grade (hS : IsUnit S) : Spec.push S (standardFiltration p) = F := by
  ext r v
  obtain ⟨x, rfl⟩ := mat_surj hS v
  rw [mulVec_mem_push_iff hS, (hf.proj r).mem_iff, mulVec_mulVec, P_columns hf hc,
      ← mulVec_mulVec, (mulVec_injective_of_isUnit hS).eq_iff, mem_standardFiltration]
  constructor
  · intro hx
    funext i
    rw [mulVec_diagonal]
    by_cases hi : r ≤ p i
    · simp [hi]
    · simp [hx i (not_le.mp hi)]
  · intro he i hi
    have h := congrFun he i
    rw [mulVec_diagonal, ite_eq_right (not_le.mpr hi), zero_mul] at h
    exact h.symm

end

lemma metric (h : PolarizedFlagFrame B F p S) : Sᴴ * B.H F * S = 1 :=
  (metric_grade h.positive h.grade).mpr h.diag

-- Extract an orthonormal basis subordinate to the grades.
private lemma columns {κ : Type} [Fintype κ] {M : Mat n} (h : M.PosDef)
    (E : κ → Submodule ℂ (n → ℂ)) (ht : iSup E = ⊤)
    (ho : ∀ i j, i ≠ j → ∀ x ∈ E i, ∀ y ∈ E j, star x ⬝ᵥ M *ᵥ y = 0) :
    ∃ (p : n → κ) (S : Mat n),
      (∀ i, S *ᵥ Pi.single i 1 ∈ E (p i)) ∧ Sᴴ * M * S = 1 := by
  classical
  let := M.toNormedAddCommGroup h
  let := M.toSeminormedAddCommGroup h.posSemidef
  let := M.toInnerProductSpace h.posSemidef
  have he : OrthogonalFamily ℂ (fun i => E i) fun i => (E i).subtypeₗᵢ := by
    intro i j hij x y
    exact (dotProduct_comm (M *ᵥ y.val) (star x.val)).trans (ho i j hij _ x.2 _ y.2)
  have hd : DirectSum.IsInternal E := he.isInternal_iff.mpr (by rw [ht]; simp)
  have hn := Module.finrank_fintype_fun_eq_card ℂ (η := n)
  let e := (Fintype.equivFin n).symm
  let b := (hd.subordinateOrthonormalBasis hn he).reindex e
  refine ⟨fun i => hd.subordinateOrthonormalBasisIndex hn (e.symm i) he,
    of (fun i j => b j i), fun i => ?_, ?_⟩
  · rw [mulVec_single_one]
    change b i ∈ _
    unfold b
    rw [OrthonormalBasis.reindex_apply]
    exact hd.subordinateOrthonormalBasis_subordinate hn _ he
  · ext i j
    rw [mul_assoc, mul_apply', one_apply]
    exact (dotProduct_comm (star (b i)) (M *ᵥ b j)).trans (b.inner_eq_ite i j)

/-- Every positive flag admits a frame for some choice of degrees. -/
lemma of_positive (hf : B.Positive F) : ∃ p S, PolarizedFlagFrame B F p S := by
  let E : (i : B.steps) → Submodule ℂ (n → ℂ) := fun i => hf.flag.grade i
  have ht : iSup E = ⊤ := by
    refine top_unique fun v _ => ?_
    rw [← one_mulVec v, ← hf.sum_gr, sum_mulVec]
    exact Submodule.sum_mem _ fun i hi => (le_iSup E ⟨i, hi⟩) ((hf.proj_gr i).mem v)
  have ho (i j) (hij : i ≠ j) (x) (hx : x ∈ E i) (y) (hy : y ∈ E j) :
      star x ⬝ᵥ B.H F *ᵥ y = 0 := by
    rw [← (hf.proj_gr _).fix _ hx, adjoint_dot, mulVec_mulVec, hf.H_gr,
      ← mulVec_mulVec, hf.gr_grade hy, ite_eq_right (fun h => hij (Subtype.ext h)),
      mulVec_zero, dotProduct_zero]
  obtain ⟨p, S, hc, h⟩ := columns hf.posDef E ht ho
  have u : IsUnit S := isUnit_of_mul_isUnit_right (h.symm ▸ isUnit_one)
  exact ⟨_, S, u, fun i => (p i).2, push_grade hf hc u, (metric_grade hf hc).mp h⟩

end PolarizedFlagFrame

def standardPairing (p : n → ℤ) : Pairing n where
  Q := standardPairingMatrix p
  herm := PolarizedFlagFrame.isHermitian_standardPairingMatrix p
  isUnit := isUnit_of_mul_isUnit_right
    (show IsUnit (standardPairingMatrix p * standardPairingMatrix p) from (PolarizedFlagFrame.standardPairingMatrix_sq p).symm ▸ isUnit_one)
  L := Finset.univ.sup fun i => (p i).natAbs

namespace PolarizedFlagFrame

lemma standardPairing_frame (p : n → ℤ) : PolarizedFlagFrame (standardPairing p) (standardFiltration p) p 1 where
  isUnit := isUnit_one
  step i := by
    have l : (p i).natAbs ≤ (standardPairing p).L :=
      Finset.le_sup (f := fun i => (p i).natAbs) (Finset.mem_univ i)
    apply Finset.mem_Icc.mpr
    change -(standardPairing p).L ≤ p i ∧ p i ≤ (standardPairing p).L
    omega
  push := by simp
  diag := by simp [standardPairing]

variable {B : Pairing n} {F G : Filtration n} {p : n → ℤ} {S T : Mat n}

lemma compose_standard (h : PolarizedFlagFrame B F p S)
    (h' : PolarizedFlagFrame (standardPairing p) G p T) :
    PolarizedFlagFrame B (Spec.push S G) p (S * T) where
  isUnit := h.isUnit.mul h'.isUnit
  step := h.step
  push := by rw [push_mul, h'.push]
  diag := by
    rw [conjTranspose_mul, mul_assoc Tᴴ, mul_assoc Tᴴ,
      ← mul_assoc (_ * _), h.diag, ← mul_assoc]
    exact h'.diag

lemma normalize (h : PolarizedFlagFrame B F p S) (h' : PolarizedFlagFrame B G p T) :
    PolarizedFlagFrame (standardPairing p) (Spec.push S⁻¹ G) p (S⁻¹ * T) where
  isUnit := (mat_inv_unit h.isUnit).mul h'.isUnit
  step := (standardPairing_frame p).step
  push := by rw [push_mul, h'.push]
  diag := by
    calc
      _ = (S⁻¹ * T)ᴴ * standardPairingMatrix p * (S⁻¹ * T) := rfl
      _ = (S * (S⁻¹ * T))ᴴ * B.Q * (S * (S⁻¹ * T)) := by
        rw [← h.diag, conjTranspose_mul S]
        simp only [mul_assoc]
      _ = _ := by rw [← mul_assoc S S⁻¹, mat_mul_inv h.isUnit, one_mul, h'.diag]

lemma normalize_self (h : PolarizedFlagFrame B F p S) : Spec.push S⁻¹ F = standardFiltration p := by
  rw [← h.push, ← push_mul, mat_inv_mul h.isUnit, push_one]

end PolarizedFlagFrame

end OAI.NumberTheory.Transcendence.IteratedPeriods
