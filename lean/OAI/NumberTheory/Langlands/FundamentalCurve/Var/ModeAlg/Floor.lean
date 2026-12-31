module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.MatrixBase

/-!
# Permanent pins and spread extension
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

variable {e : κ → ι} (p : ι → Bool)

lemma floor_submatrix (he : Function.Injective e) :
    (M.floor p).submatrix e e = M.floor (p ∘ e) := by
  classical
  ext i j : 1
  simp [floor, eye_apply, he.eq_iff]

@[simp] lemma floor_false : M.floor (fun _ : ι => false) = M.eye _ := by
  ext i j : 1; simp [floor]

@[simp] lemma floor_true : M.floor (fun _ : ι => true) = (4/3 : ℝ) • M.eye _ := by
  ext i j : 1; simp [floor]

lemma hermitian_floor : (M.floor p).IsHermitian := by
  classical
  ext i j : 1
  by_cases h : i = j
  · subst j; cases h : p i <;> simp [floor, h, eye_apply]
  · simp [floor, eye_apply, h, Ne.symm h]

lemma floor_sumElim (s : κ → Bool) :
    M.floor (Sum.elim p s) = M.attach (M.floor p) 0 (M.floor s) := by
  classical
  ext (i|i) (j|j) : 1 <;> simp [floor, attach, eye_apply]

lemma pins_sumElim (f : κ → ι) (g : τ → ι) :
    M.pins (Sum.elim f g) = fromCols (M.pins f) (M.pins g) := by
  ext i (j|j) : 1 <;> rfl

lemma entry_pins [Fintype ι] (i : ι → τ) (e : κ → ι) :
    M.entry i * M.pins e = M.pins (i ∘ e) := by
  rw [pins, Matrix.mul_smul, M.entry_mul_entry, pins]

lemma resp_eye_pins [Fintype ι] (he : Function.Injective e) :
    M.resp (M.eye _) (M.pins e) = (3/4 : ℝ) • M.eye _ := by
  rw [resp, M.mul_eye, pins, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    star_trivial, smul_smul, M.entry_isometry he, ← one_smul ℝ (M.eye κ)]
  norm_num
  module

lemma entry_projection_apply [Fintype κ] (he : Function.Injective e)
    (hp : ∀ i, p i = true ↔ i ∈ Set.range e) (i j) :
    (M.entry e * (M.entry e)ᴴ) i j = if p i then M.eye ι i j else 0 := by
  classical
  rw [mul_apply]
  split
  next hi =>
    obtain ⟨k, rfl⟩ := (hp i).mp hi
    rw [Finset.sum_eq_single k]
    · simp [eye_apply, apply_ite (star), eq_comm]
    · intro u _ hu
      simp [he.eq_iff, Ne.symm hu]
    · simp
  next hi =>
    apply Finset.sum_eq_zero
    intro k _
    have : i ≠ e k := fun h => hi ((hp i).mpr ⟨k, h.symm⟩)
    simp [this]

variable [Fintype ι] [Fintype κ]

lemma basePD_pins (he : Function.Injective e) : M.BasePD (M.pins e) := by
  rw [M.basePD_iff_resp, M.resp_eye_pins he]
  exact M.pd_eye.smul (by norm_num)

lemma fullCov_pins (he : Function.Injective e)
    (hp : ∀ i, p i = true ↔ i ∈ Set.range e) :
    M.fullCov (M.pins e) = M.floor p := by
  rw [(M.basePD_pins he).fullCov_eq, M.resp_eye_pins he,
    M.pd_eye.inv_smul (by norm_num), M.inv_eye, Matrix.mul_smul, M.mul_eye, pins,
    conjTranspose_smul, star_trivial, smul_smul, Matrix.smul_mul, Matrix.mul_smul]
  ext i j : 1
  simp only [Matrix.add_apply, Matrix.smul_apply, floor, of_apply,
    M.entry_projection_apply p he hp]
  split
  · module
  · simp

lemma above_iff_margin (X : M.Sq ι) (he : Function.Injective e)
    (hp : ∀ i, p i = true ↔ i ∈ Set.range e) :
    M.Above X p ↔ M.Margin X (M.pins e) := by
  rw [Above, Margin, and_iff_right (M.basePD_pins he), M.fullCov_pins p he hp]

lemma above_iff (X : M.Sq ι) :
    M.Above X p ↔ M.Margin X (M.pins (Subtype.val (p := fun i => p i = true))) :=
  M.above_iff_margin p X Subtype.val_injective (fun _ => by simp)

variable {M p} {X : M.Sq ι}

omit [Fintype ι] in
lemma Above.diff (h : M.Above X p) : M.PD (X - M.floor p) := h

lemma Above.pd (h : M.Above X p) : M.PD X := ((M.above_iff p X).mp h).pd

lemma Above.gt_eye (h : M.Above X p) : M.PD (X - M.eye _) :=
  ((M.above_iff p X).mp h).gt_eye

omit [Fintype ι] [Fintype κ] in
lemma Above.submatrix (h : M.Above X p) (he : Function.Injective e) :
    M.Above (X.submatrix e e) (p ∘ e) := by
  rw [Above, ← M.floor_submatrix p he]
  exact h.diff.submatrix he

lemma Above.attach_zero {C : M.Sq κ} {s : κ → Bool}
    (h : M.Above X p) (h' : M.Above C s) :
    M.Above (M.attach X 0 C) (Sum.elim p s) := by
  rw [Above, M.floor_sumElim, ← M.attach_sub, sub_self]
  exact h.diff.attach_zero h'.diff

lemma above_split (he : Function.Injective e)
    (h0 : ∀ j, p (e j) = false)
    {s : ι → Bool} (hs : ∀ i, s i = true ↔ p i = true ∨ i ∈ Set.range e)
    (hx : M.PD X) :
    M.Above X s ↔ M.Above (M.undo X (M.pins e)) p := by
  let a : {i // p i = true} → ι := Subtype.val
  have hd (i j) : a i ≠ e j := fun t => by
    have hi : p (a i) = true := i.property
    simp [t, h0] at hi
  have hinj : Function.Injective (Sum.elim a e) := by
    rintro (i|i) (j|j) t
    · exact congrArg _ (Subtype.ext t)
    · exact False.elim (hd i j t)
    · exact False.elim (hd j i t.symm)
    · exact congrArg _ (he t)
  have hp (i : ι) : s i = true ↔ i ∈ Set.range (Sum.elim a e) := by
    rw [hs]
    constructor
    · rintro (h|⟨j, rfl⟩)
      · exact ⟨Sum.inl ⟨i, h⟩, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
    · rintro ⟨i|j, rfl⟩
      · exact .inl i.property
      · exact .inr ⟨j, rfl⟩
  rw [M.above_iff_margin s X hinj hp, M.pins_sumElim, hx.margin_fromCols, M.above_iff p]

lemma Above.install (h : M.Above X p) (he : Function.Injective e)
    (h0 : ∀ j, p (e j) = false)
    {s : ι → Bool} (hs : ∀ i, s i = true ↔ p i = true ∨ i ∈ Set.range e)
    (hp : M.PD (M.resp X (M.pins e))) :
    M.Above (M.install X (M.pins e)) s := by
  rw [above_split he h0 hs (h.pd.install hp), h.pd.undo_install hp]
  exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
variable {M : ModeAlg} {ι κ : Type}

namespace Pool
variable {α : Type} (P : M.Pool α)

lemma realize [Fintype κ] (p : κ → Bool) (w : κ → α) (Y : M.Sq κ)
    (h : M.Above Y p) :
    ∃ k : κ ↪ P.Addr,
      (∀ j, P.perm (k j) = p j) ∧ (∀ j, P.v (k j) = w j) ∧ P.X.submatrix k k = Y := by
  obtain ⟨k, -, t⟩ := P.extend
    (Function.Embedding.ofIsEmpty (α := Empty))
    (Function.Embedding.ofIsEmpty)
    p w Y h (by simp) (by simp) (Subsingleton.elim ..)
  exact ⟨k, t⟩

lemma extend_attach [Fintype ι] [Fintype κ] (l : ι ↪ P.Addr)
    (p : κ → Bool) (w : κ → α)
    (B : M.Rect ι κ) (C : M.Sq κ)
    (h : M.Above (M.attach (P.X.submatrix l l) B C) (Sum.elim (P.perm ∘ l) p)) :
    ∃ k : ι ⊕ κ ↪ P.Addr,
      (∀ i, k (Sum.inl i) = l i) ∧
      (∀ j, P.perm (k (Sum.inr j)) = p j) ∧ (∀ j, P.v (k (Sum.inr j)) = w j) ∧
      P.X.submatrix k k = M.attach (P.X.submatrix l l) B C := by
  obtain ⟨k, he, hp, hw, hy⟩ := P.extend ⟨Sum.inl, Sum.inl_injective⟩ l _
    (Sum.elim (P.v ∘ l) w) _ h (fun _ => rfl) (fun _ => rfl) rfl
  exact ⟨k, he, fun j => hp (Sum.inr j), fun j => hw (Sum.inr j), hy⟩

end Pool
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

/-!
## Attaching spread coordinates and installing them
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

/-- Extended covariance, with intended response `S` when installing half pins
at the new coordinates. -/
def spread (X : M.Sq ι) (B : M.Rect ι κ) (S : M.Sq κ) : M.Sq (ι ⊕ κ) :=
  M.attach X ((2:ℝ) • B) ((4:ℝ) • (M.eye _ - S))

lemma rows_smul (B : M.Rect ι κ) (C : M.Rect τ κ) (r : ℝ) :
    fromRows (r • B) (r • C) = r • fromRows B C := by
  ext (i|i) j : 1 <;> rfl
lemma rows_add (B B' : M.Rect ι κ) (C C' : M.Rect τ κ) :
    fromRows (B+B') (C+C') = fromRows B C + fromRows B' C' := by
  ext (i|i) j : 1 <;> rfl

lemma sandwich_rows [Fintype κ] {S : M.Sq κ} (h : S.IsHermitian)
    (B : M.Rect ι κ) (C : M.Rect τ κ) :
    M.sandwich (fromRows B C) S =
      M.attach (M.sandwich B S) (B * S * Cᴴ) (M.sandwich C S) := by
  rw [sandwich_apply, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul B C S, fromRows_mul_fromCols]
  simp only [attach, sandwich_apply, conjTranspose_mul, conjTranspose_conjTranspose,
    h.eq, Matrix.mul_assoc]

lemma gram_rows [Fintype κ] (B : M.Rect ι κ) (C : M.Rect τ κ) :
    fromRows B C * (fromRows B C)ᴴ =
      M.attach (B * Bᴴ) (B * Cᴴ) (C * Cᴴ) := by
  simpa [sandwich_apply] using M.sandwich_rows M.hermitian_eye B C

variable [Fintype ι] [Fintype κ] (X : M.Sq ι) (B : M.Rect ι κ) (S : M.Sq κ)

omit [Fintype κ] in
lemma resp_pins (e : κ → ι) :
    M.resp X (M.pins e) = M.eye _ - (1/4:ℝ) • X.submatrix e e := by
  rw [resp, pins, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    ← M.submatrix_eq_mul, star_trivial, smul_smul]
  norm_num

lemma resp_spread : M.resp (M.spread X B S) (M.pins Sum.inr) = S := by
  rw [resp_pins, spread, attach_inr_inr]
  module

lemma spread_mul_pins :
    M.spread X B S * M.pins Sum.inr = fromRows B ((2:ℝ) • (M.eye _ - S)) := by
  have e : (M.spread X B S).submatrix id Sum.inr =
      fromRows ((2:ℝ) • B) ((4:ℝ) • (M.eye _ - S)) := by
    ext (i|i) j : 1 <;> rfl
  rw [pins, Matrix.mul_smul, M.mul_entry, e, ← M.rows_smul]
  congr 1 <;> module

variable {S}

lemma install_spread (hs : M.PD S) :
    M.install (M.spread X B S) (M.pins Sum.inr) =
      M.attach (X + M.sandwich B (M.inv S))
        ((2:ℝ) • (B * M.inv S)) ((4:ℝ) • (M.inv S - M.eye _)) := by
  have e : ((2:ℝ) • (M.eye _ - S)).IsHermitian :=
    (M.hermitian_eye.sub hs.hermitian).smul (by rfl)
  have t : M.inv S * ((2:ℝ) • (M.eye _ - S))ᴴ = (2:ℝ) • (M.inv S - M.eye _) := by
    rw [e.eq, Matrix.mul_smul, Matrix.mul_sub, M.mul_eye, hs.inv_mul_eye]
  rw [install, resp_spread, spread_mul_pins, ← sandwich_apply,
    M.sandwich_rows hs.inv.hermitian, spread, ← M.attach_add]
  congr 1
  · rw [Matrix.mul_assoc, t, Matrix.mul_smul, Matrix.mul_sub, M.mul_eye]
    module
  · rw [sandwich_apply, Matrix.mul_assoc, t, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.sub_mul, M.eye_mul, M.mul_eye, hs.mul_inv_eye]
    module

lemma install_spread_scalar {a : ℝ} (ha : 0 < a) :
    M.install (M.spread X B (a • M.eye _)) (M.pins Sum.inr) =
      M.attach (X + a⁻¹ • (B * Bᴴ))
        ((2/a) • B) ((4*(a⁻¹-1)) • M.eye _) := by
  rw [install_spread M X B (M.pd_eye.smul ha), M.pd_eye.inv_smul ha.ne', M.inv_eye,
    sandwich_apply, Matrix.mul_smul, M.mul_eye, Matrix.smul_mul,
    div_eq_mul_inv, smul_smul]
  congr 1
  module

variable {M X B} {p : ι → Bool}

lemma Above.install_pins {Y : M.Sq (ι ⊕ κ)} (h : M.Above Y (Sum.elim p (fun _ => false)))
    (hr : M.PD (M.resp Y (M.pins Sum.inr))) :
    M.Above (M.install Y (M.pins Sum.inr)) (Sum.elim p (fun _ => true)) := by
  exact h.install Sum.inr_injective (by simp) (by rintro (i|i) <;> simp) hr

open Filter Topology
/-- Small spreads are legal. -/
lemma Above.small_spread (h : M.Above X p) (B : M.Rect ι κ) (r : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0,
      M.Above (M.spread X (t • B) ((t^2*r) • M.eye _)) (Sum.elim p (fun _ => false)) := by
  let P := M.floor (Sum.elim p (fun _ : κ => false))
  let f (t : ℝ) := M.spread X (t • B) ((t^2*r) • M.eye _) - P
  have c : Continuous f := by
    unfold f spread attach
    fun_prop
  have z : M.PD (f 0) := by
    unfold f spread P
    simp only [zero_smul, smul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, sub_zero, floor_sumElim, floor_false, ← M.attach_sub]
    refine h.diff.attach_zero ?_
    rw [show (4:ℝ) • M.eye κ - M.eye κ = (3:ℝ) • M.eye κ by module]
    exact M.pd_eye.smul (by norm_num)
  filter_upwards [c.continuousAt.eventually z.near] with t ht
  refine ht (IsHermitian.sub ((M.hermitian_attach ..).mpr ⟨h.pd.hermitian, ?_⟩)
    (M.hermitian_floor _))
  exact (M.hermitian_eye.sub (M.hermitian_eye.smul (by rfl))).smul (by rfl)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
