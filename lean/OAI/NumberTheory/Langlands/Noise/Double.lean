module

public import OAI.NumberTheory.Langlands.Noise.API
public import OAI.Probability.Langlands.Cov.Size
public import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Frame gate with auxiliary stack

Four shears implementing opposite frames, all wires allowed their own levels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise

open EN Probability.Langlands.Cov Lab
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι]

theorem fits_iff [DecidableEq ι] (k : ℕ) (Q : Point ι) :
    Fits k Q ↔ SmallPt (bound k) Q :=
  ⟨fun h ↦ ⟨h.norm_le, h.inv_le⟩, fun h ↦ ⟨h.norm_le, h.inv_le⟩⟩

namespace Palette

open ArithmeticGeometry.Langlands Probability.Langlands

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {S : Setup E K} {k D : ℕ} (P : Palette S k D)

/-- Low-list simulation of matrix multiplication. -/
def linMat {κ : Type} (M : Matrix κ ι ℂ) (x : ι → Word K k) (j : κ) : Word K k :=
  ∑ i, P.lin (M j i) (x i)

theorem arrows_linMat {κ : Type} [Fintype κ] (l : ι → ℕ) (m : κ → ℕ)
    {M : Matrix κ ι ℂ} (h : ‖M‖ ≤ bound k) :
    P.Arrows l m M (P.linMat M) :=
  ⟨fun j i ↦ P.lin (M j i), fun _ _ ↦ .lin ((entry_le ..).trans h), fun _ _ ↦ rfl⟩

variable [DecidableEq ι]

local notation "mat" => Matrix ι ι ℂ
local notation "box" => stack ι (Word K k)
local notation "both" => Lab.prod box box

/-- Frame on the first stack and inverse frame on the second (up to simulation). -/
def doubleGate (F : Frame ι) : Gate both both :=
  sumGate.symm.trans <| (
    (upperGate (P.linMat (-((F⁻¹ : Frame ι) : mat)))).trans <|
    (lowerGate (P.linMat ((F : mat) - 1))).trans <|
    (upperGate (P.linMat 1)).trans
    (lowerGate (P.linMat (((F⁻¹ : Frame ι) : mat) - 1)))).trans sumGate

theorem doubleGate_apply (F : Frame ι) (x y : ι → Word K k) :
    P.doubleGate F (x,y) =
    let a := x + P.linMat (-((F⁻¹ : Frame ι) : mat)) y
    let b := y + P.linMat ((F : mat) - 1) a
    let c := a + P.linMat 1 b
    (c, b + P.linMat (((F⁻¹ : Frame ι) : mat) - 1) c) := rfl

theorem doubleGate_symm_apply (F : Frame ι) (x y : ι → Word K k) :
    (P.doubleGate F).symm (x,y) =
    let b := y - P.linMat (((F⁻¹ : Frame ι) : mat) - 1) x
    let a := x - P.linMat 1 b
    let d := b - P.linMat ((F : mat) - 1) a
    (a - P.linMat (-((F⁻¹ : Frame ι) : mat)) d, d) := by
  apply (P.doubleGate F).injective
  rw [Gate.apply_symm_apply, doubleGate_apply]
  simp only [sub_add_cancel]

theorem factor_double (F : Frame ι) :
    lower (((F⁻¹ : Frame ι) : mat) - 1) * upper (1 : mat) *
      lower ((F : mat) - 1) * upper (-((F⁻¹ : Frame ι) : mat)) = F.prod F⁻¹ := by
  apply Units.ext
  simp only [Units.val_mul, Frame.coe_prod, coe_lower, coe_upper, Matrix.fromBlocks_multiply,
    mul_one, one_mul, zero_mul, mul_zero, zero_add, add_zero, sub_add_cancel, add_sub_cancel,
    mul_sub, Units.inv_mul, sub_add_sub_cancel, sub_self, mul_neg,
    Units.mul_inv, neg_add_cancel, neg_zero]

/-- Intermediate hypothesis: congruence estimates for linear-simulation
shears. Used both to construct good profiles and to transport them. -/
structure LinShear (G : Geo finiteKit) (l : ι ⊕ ι → ℕ) (L ε : ℝ) : Prop where
  lower {Q : Point (ι ⊕ ι)} (hQ : SmallPt L Q) {M : mat} (hM : ‖M‖ ≤ L) :
    dist (push (lowerGate (P.linMat M)) (P.profile G l Q))
      (P.profile G l (lower M • Q)) ≤ ε
  upper {Q : Point (ι ⊕ ι)} (hQ : SmallPt L Q) {M : mat} (hM : ‖M‖ ≤ L) :
    dist (push (upperGate (P.linMat M)) (P.profile G l Q))
      (P.profile G l (upper M • Q)) ≤ ε

variable {P} {G : Geo finiteKit}

omit [Fintype ι] [DecidableEq ι] in
private theorem step {A B C : Lab finiteKit} {x : State G A} {y : State G B} {z : State G C}
    {f : Gate A B} {g : Gate B C} {a b : ℝ}
    (hf : dist (push f x) y ≤ a) (hg : dist (push g y) z ≤ b) :
    dist (push (f.trans g) x) z ≤ a+b := by
  rw [push_trans]
  apply (dist_triangle _ (push g y) _).trans
  rw [dist_push]
  exact add_le_add hf hg

theorem LinShear.doubleGate_est {l m : ι → ℕ} {L ε}
    (h : P.LinShear G (Sum.elim l m) L ε)
    (hP : P.Exact) (hG : Physical G)
    {r : ℝ} (hr : 4 ≤ r) (hL : r^14 ≤ L)
    {Q R : Point ι} {F : Frame ι}
    (hQ : SmallPt r Q) (hR : SmallPt r R) (hF : Short r F) :
    dist (push (P.doubleGate F) (P.profile G l Q ⊗ₑ P.profile G m R))
      (P.profile G l (F • Q) ⊗ₑ P.profile G m (F⁻¹ • R)) ≤ 4*ε := by
  rw [← hP.prod hG, ← hP.prod hG, doubleGate, push_trans, push_symm_push,
    push_trans, dist_push, ← prod_smul_prod, ← factor_double]
  simp only [mul_smul]
  let N : mat := -((F⁻¹ : Frame ι) : mat)
  let M : mat := (F : mat) - 1
  have h₁ : 1 ≤ r := by linarith
  have h₂ : r+r+r+r ≤ r^2 := by nlinarith only [hr]
  have h₃ (i : ℕ) (hi : i ≤ 14) : r^i ≤ L :=
    (pow_le_pow_right₀ h₁ hi).trans hL
  have hrL : r+r ≤ L := by linarith [h₃ 2 (by decide)]
  have hN : ‖N‖ ≤ r := (norm_neg _).le.trans hF.inv_le
  have hdim := hF.dim_le
  have hone : ‖(1 : mat)‖ ≤ r := norm_mat_one.le.trans hdim
  have hM : ‖M‖ ≤ r+r := (norm_sub_le ..).trans (add_le_add hF.norm_le hone)
  have grow {x} (hx : x ≤ r+r) : √(Fintype.card ι) + x + √(Fintype.card ι) ≤ r^2 :=
    by linarith only [h₂, hdim, hx]
  have hr2 : r ≤ r+r := by linarith only [hr]
  have sN : Short (r^2) (Cov.upper N) := (Short.upper _).mono (grow (hN.trans hr2))
  have sM : Short (r^2) (Cov.lower M) := (Short.lower _).mono (grow hM)
  have sO : Short (r^2) (Cov.upper (1 : mat)) :=
    (Short.upper _).mono (grow (hone.trans hr2))
  have h0 : SmallPt (r^2) (Q.prod R) := (hQ.prod hR).mono (by linarith only [hr,h₂])
  have h1 := (h0.smul sN).mono (s := r^6) (by apply le_of_eq; ring)
  have h2 := (h1.smul sM).mono (s := r^10) (by apply le_of_eq; ring)
  have h3 := (h2.smul sO).mono (s := r^14) (by apply le_of_eq; ring)
  rw [show 4*ε = ε+(ε+(ε+ε)) by ring]
  have ht := hr2.trans hrL
  exact step (h.upper (h0.mono (h₃ _ (by decide))) (hN.trans ht)) <|
    step (h.lower (h1.mono (h₃ _ (by decide))) (hM.trans hrL)) <|
    step (h.upper (h2.mono (h₃ _ (by decide))) (hone.trans ht)) <|
    h.lower (h3.mono hL)
      ((norm_sub_le ..).trans ((add_le_add hF.inv_le hone).trans hrL))

theorem Good.linShear {n} (h : P.Good n) (hG : Physical G)
    (hι : Fintype.card ι ≤ n) {l : ι ⊕ ι → ℕ} (hl : ∀ i, Level k (l i)) :
    P.LinShear G l (bound k) (speed G K k * tiny k) where
  lower hQ _ hM := h.lower_est hG hι hι hl ((fits_iff ..).mpr hQ) (arrows_linMat _ _ _ hM)
  upper hQ _ hM := h.upper_est hG hι hι hl ((fits_iff ..).mpr hQ) (arrows_linMat _ _ _ hM)

theorem Good.doubleGate_est {n} (h : P.Good n) (hG : Physical G)
    (hι : Fintype.card ι ≤ n)
    {l m : ι → ℕ} (hl : ∀ i, Level k (l i)) (hm : ∀ i, Level k (m i))
    {r : ℝ} (hr : 4 ≤ r) (hb : r^14 ≤ bound k)
    {Q R : Point ι} {F : Frame ι}
    (hQ : SmallPt r Q) (hR : SmallPt r R) (hF : Short r F) :
    dist (push (P.doubleGate F) (P.profile G l Q ⊗ₑ P.profile G m R))
      (P.profile G l (F • Q) ⊗ₑ P.profile G m (F⁻¹ • R)) ≤
        4 * (speed G K k * tiny k) :=
  (h.linShear hG hι (Sum.forall.mpr ⟨hl, hm⟩)).doubleGate_est h.toExact hG hr hb hQ hR hF

end Palette
end OAI.NumberTheory.Langlands.Noise
