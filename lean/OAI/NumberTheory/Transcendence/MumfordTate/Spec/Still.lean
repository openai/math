module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
public import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization
import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure
import OAI.NumberTheory.Transcendence.Groups.RSys.PureMHS

/-!
# Still frames of a varying system
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
open Curves Groups Matrix
open scoped Kronecker ComplexOrder

variable {n m : Type} [DecidableEq n] [DecidableEq m] [Fintype n] [Fintype m]
variable {w u : ℤ}

structure Still (X : RSys ⊤ HT n) (w : ℤ) (B : Matrix n n ℂ) : Prop where
  mhs : X.IsMHS id
  pure : X.PureWeight id w
  polar : X.IsPolarization weilParam (line w) B

lemma gl1_line (w : ℤ) (t : HT) :
    gl1 ((line w).T t) = (t.1 * t.2) ^ w := gl1.apply_symm_apply _

lemma tate_line : (line (-1)).TateAction id := by
  intro t
  rw [id, gl1_line, _root_.zpow_neg_one]


lemma line_eq (w : ℤ) : line w = (line (-1)).linePow (-w) := by
  refine RSys.ext (by simp [line]) (funext fun t => gl1.injective ?_)
  rw [RSys.linePow_T, map_zpow, gl1_line, gl1_line, ← _root_.zpow_mul, neg_mul_neg, one_mul]

lemma line_zero : line 0 = .unit .. := by rw [line_eq, neg_zero, RSys.linePow_zero]

lemma line_neg (w : ℤ) : line (-w) = (line w).dual := by
  rw [line_eq, RSys.linePow_neg, ← line_eq]

lemma line_add (w u : ℤ) : line (w + u) = (line w).lineTwist (line u) := by
  rw [line_eq, neg_add, RSys.linePow_add, ← line_eq, ← line_eq]


namespace Still

variable {X : RSys ⊤ HT n} {Y : RSys ⊤ HT m}
variable {B : Matrix n n ℂ} {D : Matrix m m ℂ}

lemma tens (h : Still X w B) (k : Still Y u D) : Still (X.tens Y) (w + u) (B ⊗ₖ D) :=
  ⟨h.mhs.tens k.mhs, h.pure.tens k.pure, by rw [line_add]; exact h.polar.tens k.polar⟩

lemma dual (h : Still X w B) : Still X.dual (-w) B⁻¹ᵀ :=
  ⟨h.mhs.dual, h.pure.dual, by rw [line_neg]; exact h.polar.dual⟩

lemma F_dual (h : Still X w B) (p : ℤ) :
    X.dual.F id p = (X.F id (p + w)).map B.mulVecLin := by
  rw [h.polar.isHom.map_F_of_epi h.mhs.exhausts (mulVec_surjective_iff_isUnit.mpr h.polar.isUnit),
    line_eq, ← RSys.tateTwist, tate_line.tateTwist_F, add_neg_cancel_right]


open DirectSum

lemma part_conj (h : Still X w B) (p : ℤ) (q :  ℤ × ℤ → Prop)
    (hq : ∀ i, w = i.1 + i.2 → (q i ↔ p ≤ i.2)) :
    conjSub (X.F id p) = part (X.hodgePiece id) q := by
  simp only [RSys.F, map_iSup, h.pure.conjSub_hodgePiece h.mhs]
  rw [← (Equiv.prodComm ℤ ℤ).iSup_comp]
  simp only [Equiv.prodComm_apply, Prod.swap_swap, Prod.fst_swap, part]
  refine iSup_congr fun i => ?_
  by_cases e : w = i.1 + i.2
  · simp_rw [hq i e]
  · simp [h.pure.hodgePiece_eq_bot e]
lemma internal (h : Still X w B) : IsInternal (X.hodgePiece id) := by
  rw [← h.mhs.mhs_piece]
  exact h.mhs.mhs.internal


lemma compl (h : Still X w B) (p : ℤ) :
    IsCompl (X.F id p) (conjSub (X.F id (w + 1 - p))) := by
  rw [h.part_conj _ (fun i => ¬p ≤ i.1) (by intros; omega)]
  exact h.internal.isCompl_part _


lemma piece (h : Still X w B) (p : ℤ) :
    X.F id p ⊓ conjSub (X.F id (w - p)) ≤ X.hodgePiece id (p, w - p) := by
  rw [h.part_conj _ _ (fun _ _ => Iff.rfl), RSys.F_part, h.internal.part_inf]
  refine part_le fun i hi => ?_
  by_cases e : w = i.1 + i.2
  · have : i = (p,w-p) := Prod.ext (by omega) (by omega)
    rw [this]
  · rw [h.pure.hodgePiece_eq_bot e]
    exact bot_le

lemma mem_F_iff (h : Still X w B) (p : ℤ) (y : n → ℂ) :
    y ∈ X.F id p ↔ ∀ x ∈ X.F id (w + 1 - p), x ⬝ᵥ B *ᵥ y = 0 := by
  simp_rw [dotProduct_comm _ (B *ᵥ y)]
  rw [← mem_dotPerp, show w + 1 - p = 1 - (p - w) by omega, ← h.mhs.exhausts.dual_F,
    h.F_dual, sub_add_cancel]
  refine ⟨fun hy => ⟨y,hy,rfl⟩, ?_⟩
  rintro ⟨z,hz,e⟩
  rwa [← mulVec_injective_iff_isUnit.mpr h.polar.isUnit e]


lemma herm (h : Still X 0 B) : B.IsHermitian := by
  have sq : weilParam * weilParam = (-1,-1) := by ext <;> simp [weilParam]
  have hi : (X.T weilParam)⁻¹ = X.T weilParam := by
    symm
    rw [eq_inv_iff_mul_eq_one]
    change h.mhs.exhausts.hom weilParam * h.mhs.exhausts.hom weilParam = _
    rw [← map_mul, sq]
    exact (h.pure _).trans (by simp)
  have hh : (X.T weilParam).valᴴ = (X.T weilParam).valᵀ := by
    ext i j
    exact congrArg (fun g => g.val j i) (h.pure.twist_weil h.mhs)
  have eq := h.polar.posDef.isHermitian.eq
  rw [conjTranspose_mul, h.polar.isHom.comm, line_zero, RSys.lineTwist_unit, RSys.dual_T,
    glDual_val, hi, ← hh] at eq
  exact ((X.T weilParam).isUnit.star).mul_left_cancel eq


lemma pos (h : Still X 0 B) (p : ℤ) (x : n → ℂ) (hx : x ≠ 0)
    (h1 : x ∈ X.F id p) (h2 : star x ∈ X.F id (-p)) :
    0 < (-1 : ℝ)^p * (star x ⬝ᵥ B *ᵥ x).re := by
  rw [← Complex.re_ofReal_mul, ← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul]
  convert (Complex.pos_iff.mp (h.polar.pos hx)).1 using 1
  have he := RSys.mem_hodgePiece.mp (h.piece p ⟨h1, by rw [zero_sub]; exact h2⟩) weilParam
  rw [id, zero_sub, hodgeChar_apply] at he
  rw [he]
  simp [weilParam, ← mul_zpow, ← _root_.inv_zpow]


lemma fixed (h : Still X 0 B) {v} (hv : IsRationalPoint ℚ v) :
    (∀ t, (X.T t).val *ᵥ v = v) ↔ v ∈ X.F id 0 := by
  have eq : star v = v := hv Complex.conjAe.toRingEquiv (.rat _)
  rw [show (∀ t, (X.T t).val *ᵥ v = v) ↔ v ∈ X.hodgePiece id (0,0) by
    simp [RSys.mem_hodgePiece, hodgeChar_apply]]
  exact ⟨fun h => X.hodgePiece_le_F id (0,0) h, fun hv => h.piece 0
    ⟨hv, (mem_conjSub (X.F id 0) v).mpr (by rwa [eq])⟩⟩

end Still


variable {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : DOpen f} {V : View f a}

/-- One still frame. -/
abbrev frame (X : V.Pan n) {x : DOpen f} (γ : πpath a x) : RSys ⊤ HT n :=
  X.restrict ⊤ (.hod x γ)

lemma PureFor.still {X : V.Pan n} {B} (h : PureFor X w B) {x : DOpen f} (γ : πpath a x) :
    Still (frame X γ) w B :=
  ⟨(h.mhs x γ).restrict le_rfl rfl, h.pure x γ, h.polarization x γ⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
