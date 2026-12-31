module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume.Masks
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Venue
public import OAI.LinearAlgebra.Langlands.MatrixTape.Norm
public import OAI.ArithmeticGeometry.Langlands.Word.RedLin

/-!
# Frame masks and identification with the marker
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands

open MatrixTape

variable {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L]
variable {I : Type} [Fintype I]

abbrev Tape (I : Type) [Fintype I] (L : Type) [NontriviallyNormedField L] :=
  (I → L) ≃ₗᵢ[L] (I → L)

/-- Match of a tape basis to a marker. -/
structure Fits (e : Tape I L) (m : Marker I L) (c h : I) : Prop where
  cold : ∃ a : L, ‖a‖=1 ∧ m.cold = e (a • Pi.basisFun L I c)
  hot_norm : ‖m.hot‖ ≤ 1
  hot : ∃ b : L, ‖b‖=1 ∧ ∀ x, m.hot ⬝ᵥ e x = b * x h

namespace Fits

variable [LocalFld L]

def zip (n : ℕ) (e : Tape I L) := Word.redEquiv n e.toLinearEquiv e.norm_map

variable {n : ℕ}

lemma red_zip (e : Tape I L) {x : I → L} {w : I → Word L n} (r : Word.RedVec x w) :
    Word.RedVec (e x) (zip n e w) :=
  r.map (f:=e.toLinearMap) (fun y => (e.norm_map y).le)

lemma zip_trans (e d : Tape I L) (w : I → Word L n) :
    zip n (e.trans d) w = zip n d (zip n e w) := by
  obtain ⟨x, r⟩ := Word.exists_redVec w
  exact (red_zip _ r).unique (red_zip d (red_zip e r))

variable {e : Tape I L} {m : Marker I L} {c h : I}

lemma red_unit {a : L} (ha : ‖a‖=1) : IsUnit (Word.red n a) := by
  refine isUnit_iff_exists_inv.mpr ⟨Word.red n a⁻¹, ?_⟩
  apply ((Word.red_self ha.le).mul (Word.red_self (by rw [norm_inv, ha, inv_one]))).unique
  rw [mul_inv_cancel₀ (norm_pos_iff.mp (by rw [ha]; positivity))]
  exact .one

lemma mem_T (f : Fits e m c h) (w : I → Word L n) :
    zip n e w ∈ (m.tag n).T ↔ w h = 0 := by
  obtain ⟨x, r⟩ := Word.exists_redVec w
  obtain ⟨b, hb, bx⟩ := f.hot
  change (Word.redVec n m.hot) ⬝ᵥ zip n e w = 0 ↔ _
  have z := (Word.redVec_self f.hot_norm).dot (red_zip e r)
  rw [bx] at z
  rw [z.unique ((Word.red_self hb.le).mul (r h)), (red_unit hb).mul_right_eq_zero]

lemma mem_S (f : Fits e m c h) (w : I → Word L n) :
    zip n e w ∈ (m.tag n).S ↔ ∀ i, i ≠ c → w i = 0 := by
  classical
  obtain ⟨a, ha, ac⟩ := f.cold
  change zip n e w ∈ Submodule.span (Word L n) {Word.redVec n m.cold} ↔ _
  have hc : ‖m.cold‖ ≤ 1 := by rw [ac, e.norm_map, norm_smul, ha, norm_basisFun, one_mul]
  have k := Word.redVec_self (n:=n) hc
  have z := red_zip e ((Word.RedVec.basisFun c).smul (Word.red_self (n:=n) ha.le))
  rw [←ac] at z
  rw [k.unique z, Submodule.mem_span_singleton]
  simp only [←map_smul, (zip n e).injective.eq_iff, Pi.basisFun_apply, ←mul_smul]
  constructor
  · rintro ⟨r, rfl⟩ i hi
    simp [hi]
  · intro g
    obtain ⟨r, hr⟩ := (red_unit (n:=n) ha).exists_left_inv
    refine ⟨w c * r, ?_⟩
    rw [mul_assoc, hr, mul_one]
    funext i
    rcases eq_or_ne i c with rfl | h
    · simp
    · simp [h, g _ h]

end Fits

/-! ## Masks from frame weights -/

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {d : ι → ℕ}

abbrev hidden (f : Frame p d L) := col f.cold (1 : Blocks d L)
abbrev shown (f : Frame p d L) := row f.hot (1 : Blocks d L)

def rowWeight {W : Type} (w : ∀ i, Fin (d i) → W) (l : Shape d) := w l.1 l.2.1

omit [IsUltrametricDist L] in
lemma cancel_of_graded {W : Type} [DecidableEq W]
    (f : Frame p d L) (w : ∀ i, Fin (d i) → W)
    (h : ∀ t, (∑ i, ∑ j, if w i j = t then f.cold i * f.hot i else 0) = 0) :
    Cancel (rowWeight w) (hidden f) (shown f) := by
  intro t
  rw [dotProduct, Fintype.sum_sigma]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h t)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [rowWeight, hidden, shown, one_apply]

  rw [mul_comm (f.hot i)]

variable {f : Frame p d L} (hf : f.Basic)
variable [DecidableEq (Shape d)] {W : Type}

include hf in
lemma get_mask [DecidableEq W] (w : ∀ i, Fin (d i) → W) (sharp : Bool)
    (h : sharp = true → ∀ t, (∑ i, ∑ j, if w i j = t then f.cold i * f.hot i else 0) = 0) :
    ∃ t : Mask (Shape d) L, t.Valid (hidden f) (shown f) sharp (rowWeight w) := by
  refine Mask.exists_valid ?_ ?_ ?_ sharp (fun s => cancel_of_graded f w (h s))
  · rw [hidden, norm_col_one hf.dim_pos, hf.cold_norm]
  · rw [shown, norm_row, norm_col_one hf.dim_pos, hf.hot_norm]
  · rw [hidden, shown, row_dotProduct_col]
    simpa [mul_comm (f.hot _) (f.cold _)] using hf.orthog

def axis {A : Change (Shape d) L} (s : Safe A) : Tape (Shape d) L where
  __ := action A
  norm_map' := s.mv

omit [IsUltrametricDist L] in
lemma Solo.form {x : I → L} {i : I} (h : Solo x i) :
    x i • Pi.basisFun L I i = x := by
  classical
  funext j
  rcases eq_or_ne j i with rfl | e
  · simp
  · simp [e, h.2 _ e]

variable {t : Mask (Shape d) L} {w : Shape d → W} {sharp : Bool}

include hf in
theorem fits (h : t.Valid (hidden f) (shown f) sharp w)
    (u v : Tape (Shape d) L) (g : AbsGal ℚ_[p])
    {a : L} (ha : ‖a‖ = 1)
    (hv : ∀ x, t.full.val *ᵥ v x = a • left (f.rho g) (t.full.val *ᵥ x)) :
    Fits (v.trans ((axis h.safe).trans u)) (f.marker u.toLinearEquiv g)
      t.cold t.hot := by
  let A := t.full.val
  have hi : Integral f.rho := hf.integral
  constructor
  · let z := t.full⁻¹.val *ᵥ hidden f
    refine ⟨a⁻¹ * z t.cold, ?_, ?_⟩
    · rw [norm_mul, norm_inv, ha, inv_one, one_mul]; exact h.hidden.1
    · change u (MatrixTape.col f.cold (f.rho g)) = u (A *ᵥ v _)
      have eq : z t.cold • Pi.basisFun L _ t.cold = z := h.hidden.form
      have eq' : A *ᵥ z = hidden f := by
        unfold z A
        rw [mulVec_mulVec, t.full.mul_inv, one_mulVec]
      rw [mul_smul, eq, hv, mulVec_smul, eq', map_smul (left _), smul_inv_smul₀
        (norm_pos_iff.mp (by rw [ha]; positivity):a ≠ 0), hidden, left_col, mul_one]
  · refine (norm_dotAdj_le u.symm.toLinearMap (fun x => (u.symm.norm_map x).le) _).trans ?_
    rw [hi.norm_row hf.dim_pos, hf.hot_norm]
  · let z := shown f ᵥ* A
    refine ⟨a * z t.hot, ?_, fun x => ?_⟩
    · rw [norm_mul, ha, one_mul]; exact h.exposed.1
    · change dotAdj u.symm.toLinearMap (MatrixTape.row f.hot (f.rho g⁻¹)) ⬝ᵥ u (A *ᵥ v x) = _
      rw [dotAdj_dot]
      change _ ⬝ᵥ u.symm (u _) = _
      rw [u.symm_apply_apply, hv, dotProduct_smul, row_dotProduct_left,
        ←map_mul, inv_mul_cancel, map_one, dotProduct_mulVec]
      have eq : z t.hot • Pi.basisFun L _ t.hot = z := h.exposed.form
      rw [smul_eq_mul]
      change a * (z ⬝ᵥ x) = _
      conv_lhs => rw [←eq]
      rw [smul_dotProduct, basisFun_dot, smul_eq_mul, mul_assoc]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume
