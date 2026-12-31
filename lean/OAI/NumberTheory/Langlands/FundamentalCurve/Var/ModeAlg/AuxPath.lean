module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Floor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Split

/-!
# Auxiliary path and legality
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

/-!
Index order: A old anchors, B individuals, J new permanent pins.
Expansion U is typically a normalized repetition isometry J→B.
Phase P unitary, step parameter s (step size s²), endpoint parameter r,
spread scaling t, buffer ε, individual diagonal D.
-/

variable {A B J : Type} [Fintype J]
variable (ε t D : ℝ) (X : M.Sq A) (F : M.Rect A J) (s : ℝ)
    (P : M.Sq J) (U : M.Rect B J) (r : ℝ)

def linkMat := s • (F * P)

def cushion := D • M.eye _ - (r + ε - 1) • (U * Uᴴ)

/-- Covariance before installing permanent pins. -/
def pre : M.Sq ((A ⊕ B) ⊕ J) :=
  M.spread
    (M.attach X (M.linkMat F s P * Uᴴ) (M.cushion ε D U r))
    (t • fromRows (M.linkMat F s P) ((-r) • U))
    ((t^2*r) • M.eye _)

/-- Covariance after installing permanent pins, exhibiting decoupling.
Here the individual cushion no longer depends on r. -/
def post : M.Sq ((A ⊕ B) ⊕ J) :=
  M.attach
    (M.attach (X + (s^2/r) • (F*Fᴴ)) 0 (M.cushion ε D U 0))
    (fromRows ((2/(t*r)) • M.linkMat F s P) ((-2/t) • U))
    ((4*((t^2*r)⁻¹-1)) • M.eye _)
/-- Extended variation rows. Takes implicit index parameter `B`. -/
def gain : M.Rect ((A ⊕ B) ⊕ J) J :=
  fromRows (fromRows F 0) ((2/(t*s)) • Pᴴ)

lemma linkMat_gram (hP : P * Pᴴ = M.eye _) :
    M.linkMat F s P * (M.linkMat F s P)ᴴ = s^2 • (F*Fᴴ) := by
  rw [linkMat, conjTranspose_smul, conjTranspose_mul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, Matrix.mul_assoc F P Pᴴ, hP, M.mul_eye, smul_smul, sq]

variable {P s t}

lemma gain_gram (hP : Pᴴ * P = M.eye _) :
    M.gain (B := B) t F s P * (M.gain t F s P)ᴴ =
      M.attach (M.attach (F*Fᴴ) 0 0)
        (fromRows ((2/(t*s)) • (F*P)) 0)
        ((2/(t*s))^2 • M.eye _) := by
  rw [gain, M.gram_rows, M.gram_rows]
  simp only [conjTranspose_zero, Matrix.mul_zero, conjTranspose_smul, conjTranspose_conjTranspose,
    star_trivial]
  rw [fromRows_mul, Matrix.zero_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    hP, smul_smul, sq]

lemma post_sub (ht : t ≠ 0) (hs : s ≠ 0) (hP : Pᴴ * P = M.eye _) (r' : ℝ) :
    M.post ε t D X F s P U r - M.post ε t D X F s P U r' =
      (s^2/r - s^2/r') • (M.gain t F s P * (M.gain t F s P)ᴴ) := by
  rw [M.gain_gram F hP, post, post, sub_eq_iff_eq_add, ← M.attach_smul, ← M.attach_smul,
    ← M.rows_smul, ← M.attach_add, ← M.attach_add, ← M.rows_add]
  simp only [smul_zero, zero_add]
  congr 1
  · congr 1
    module
  · congr 1
    rw [linkMat]
    match_scalars; field_simp; ring
  · match_scalars; field_simp; ring

variable [Fintype A] [Fintype B]

lemma resp_pre :
    M.resp (M.pre ε t D X F s P U r) (M.pins Sum.inr) = (t^2*r) • M.eye _ :=
  M.resp_spread ..

variable {r}

lemma install_pre (ht : t ≠ 0) (hr : 0 < r) (hP : P * Pᴴ = M.eye _) :
    M.install (M.pre ε t D X F s P U r) (M.pins Sum.inr) = M.post ε t D X F s P U r := by
  rw [pre, post, M.install_spread_scalar _ _ (by positivity)]
  congr 1
  · rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_smul, show (t^2*r)⁻¹ * t * t = r⁻¹ by field_simp, M.gram_rows,
      ← M.attach_smul, ← M.attach_add, M.linkMat_gram F s P hP, conjTranspose_smul,
      star_trivial, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, cushion, cushion]
    congr 1 <;> match_scalars <;> field_simp <;> ring
  · rw [smul_smul, ← M.rows_smul]
    congr 1 <;> match_scalars <;> field_simp

/-- Extend flags to path indices with last block flagged according to b. -/
def mark (p : A → Bool) (b : Bool) : ((A ⊕ B) ⊕ J) → Bool :=
  Sum.elim (Sum.elim p (fun _ => false)) (fun _ => b)

lemma above_post {p : A → Bool}
    (h : M.Above (M.pre ε t D X F s P U r) (mark p false))
    (ht : t ≠ 0) (hr : 0 < r) (hP : P * Pᴴ = M.eye _) :
    M.Above (M.post ε t D X F s P U r) (mark p true) := by
  rw [← M.install_pre ε D X F U ht hr hP]
  refine h.install_pins ?_
  rw [M.resp_pre]
  exact M.pd_eye.smul (by positivity)

namespace Split
omit [Fintype A] [Fintype B]

variable {M X F U} {C : Type} {a : A → C} {b : B → C} {j : J → C}
local notation "w" => Sum.elim (Sum.elim a b) j

omit [Fintype J] in
lemma gain (hf : M.Split a j F) (hp : M.Split j j P) :
    M.Split w j (M.gain t F s P) :=
  (hf.rows (M.split_zero b j)).rows (hp.adj.smul _)

lemma cushion (hu : M.Split b j U) :
    M.Split b b (M.cushion ε D U r) :=
  ((M.split_eye b).smul _).sub ((hu.mul hu.adj).smul _)

lemma pre (hx : M.Split a a X) (hf : M.Split a j F) (hp : M.Split j j P) (hu : M.Split b j U) :
    M.Split w w (M.pre ε t D X F s P U r) :=
  (hx.attach (((hf.mul hp).smul _).mul hu.adj) (hu.cushion ε D)).attach
    (((((hf.mul hp).smul _).rows (hu.smul _)).smul _).smul _)
    (((M.split_eye j).sub ((M.split_eye j).smul _)).smul _)

lemma post (hx : M.Split a a X) (hf : M.Split a j F) (hp : M.Split j j P) (hu : M.Split b j U) :
    M.Split w w (M.post ε t D X F s P U r) :=
  ((hx.add ((hf.mul hf.adj).smul _)).attach (M.split_zero a b) (hu.cushion ε D)).attach
    ((((hf.mul hp).smul _).smul _).rows (hu.smul _))
    ((M.split_eye j).smul _)

end Split
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

/-!
## Legality and joint response of the auxiliary path
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

lemma Above.inflate {M : ModeAlg} [Fintype ι] [Fintype κ] {X : M.Sq ι}
    {p : ι → Bool} {q : κ → Bool} (h : M.Above X p)
    {W : M.Rect κ ι} (hw : Wᴴ * W = M.eye _)
    (hq : M.inflate W 1 (M.floor p) = M.floor q) {D : ℝ} (hD : 1 < D) :
    M.Above (M.inflate W D X) q := by
  have t := h.diff.inflate hw (sub_pos.mpr hD)
  rw [Above, ← hq]
  suffices M.inflate W D X - M.inflate W 1 (M.floor p) =
      M.inflate W (D-1) (X-M.floor p) by rwa [this]
  simp only [ModeAlg.inflate, sub_smul, map_sub]
  abel

variable {A B J : Type} [Fintype J]
variable (ε t D : ℝ) (X : M.Sq A) (F : M.Rect A J) (s : ℝ)
    (P : M.Sq J) (U : M.Rect B J) (r : ℝ)

lemma inflate_cushion :
    M.inflate U D (M.cushion ε D (M.eye _) r) = M.cushion ε D U r := by
  rw [inflate, cushion, cushion, M.conjTranspose_eye, M.eye_mul, sub_sub_cancel_left, map_neg,
    map_smul, sandwich_apply, M.mul_eye, ← sub_eq_add_neg]

variable {P}

private lemma rotate_cushion (hP : Pᴴ * P = M.eye _) :
    M.cushion ε D (U * Pᴴ) r = M.cushion ε D U r := by
  rw [cushion, cushion, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP, M.eye_mul]

variable [Fintype A]

lemma inflate_pre (hP : Pᴴ * P = M.eye _) :
    M.inflate (M.box (M.box (M.eye _) (U*Pᴴ)) Pᴴ) D
        (M.pre ε t D X F s (M.eye _) (M.eye _) r) =
      M.pre ε t D X F s P U r := by
  rw [pre, pre, spread, spread, M.inflate_attach, M.inflate_attach, M.inflate_cushion,
    M.inflate_eye, M.rotate_cushion ε D U r hP, linkMat, linkMat, M.mul_eye]
  congr 1
  · rw [M.eye_mul, M.conjTranspose_eye, M.mul_eye, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
  · rw [Matrix.mul_smul, Matrix.mul_smul, M.box_rows, M.eye_mul, conjTranspose_conjTranspose,
      Matrix.smul_mul, Matrix.smul_mul, fromRows_mul, Matrix.mul_smul, M.mul_eye,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, hP, M.mul_eye]
  · rw [show M.eye J - (t^2*r) • M.eye J = (1-t^2*r) • M.eye J by module,
      smul_smul, M.inflate_scalar]
    rwa [conjTranspose_conjTranspose]

variable {M ε t D X F s U r} {p : A → Bool}

lemma above_pre [Fintype B]
    (h : M.Above (M.pre ε t D X F s (M.eye _) (M.eye _) r) (mark p false))
    (hd : 1 < D) (hP : Pᴴ * P = M.eye _) (hU : Uᴴ * U = M.eye _) :
    M.Above (M.pre ε t D X F s P U r) (mark p false) := by
  rw [← M.inflate_pre ε t D X F s U r hP]
  refine h.inflate ?_ ?_ hd
  · refine M.box_isometry (M.box_isometry (by simp) ?_) ?_
    · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᴴ, hU, M.eye_mul, M.coisometry hP]
    · rw [conjTranspose_conjTranspose, M.coisometry hP]
  · simp only [mark, M.floor_sumElim, M.floor_false, M.inflate_attach, M.inflate_eye,
      Matrix.mul_zero, Matrix.zero_mul]
    simp [inflate]


lemma Above.pre_mono [Fintype B] {d : ℝ}
    (h : M.Above (M.pre ε t d X F s P U r) (mark p false)) (hd : d ≤ D) :
    M.Above (M.pre ε t D X F s P U r) (mark p false) := by
  have he : M.PSD (M.pre ε t D X F s P U r - M.pre ε t d X F s P U r) := by
    unfold pre spread
    rw [← M.attach_sub, ← M.attach_sub]
    simp only [cushion, sub_self, sub_sub_sub_cancel_right, ← sub_smul]
    exact (M.psd_zero.attach_zero (M.psd_eye.smul (sub_nonneg.mpr hd))).attach_zero M.psd_zero
  rw [Above, ← sub_add_sub_cancel _ (M.pre ε t d X F s P U r), add_comm]
  exact h.diff.add he

open Filter Topology

/-- Choose D sufficiently large; then a sufficiently small spread scaling t.
Uniformly in P and U, even without bound on the size of B. -/
lemma Above.eventually_pre (h : M.Above X p) (F : M.Rect A J) (ε s r : ℝ) :
    ∀ᶠ D in atTop, ∀ᶠ t in 𝓝 (0:ℝ),
      ∀ (B : Type) [Fintype B] (P : M.Sq J) (U : M.Rect B J),
        Pᴴ * P = M.eye _ → Uᴴ * U = M.eye _ →
        M.Above (M.pre ε t D X F s P U r) (mark p false) := by
  let G := M.linkMat F s (M.eye _)
  have high : ∀ᶠ D in atTop, M.Above
      (M.attach X (G * (M.eye _)ᴴ) (M.cushion ε D (M.eye _) r)) (Sum.elim p (fun _ => false)) := by
    have herm : ((-(r+ε)) • M.eye J).IsHermitian := M.hermitian_eye.smul (by rfl)
    filter_upwards [h.diff.eventually_attach G herm] with D hD
    rw [Above, M.floor_sumElim, M.floor_false, ← M.attach_sub, cushion, M.conjTranspose_eye,
      M.mul_eye, M.eye_mul, sub_zero,
      show D • M.eye J - (r + ε - 1) • M.eye J - M.eye J =
        (-(r+ε)) • M.eye J + D • M.eye J from ?_]
    · exact hD
    · module
  filter_upwards [eventually_gt_atTop 1, high] with D hd hD
  filter_upwards [hD.small_spread (fromRows G ((-r) • M.eye _)) r] with t ht
  exact fun _ _ _ _ => above_pre ht hd

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

/-! ## Joint response -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix

lemma det_scalar (M : ModeAlg) (ι : Type) [Fintype ι] {s : ℝ} (hs : 0 ≤ s) :
    M.det (s • M.eye ι) = s ^ (M.a * Fintype.card ι) := by
  classical
  rw [M.det_eq, M.eye_eq, M.flat_smul, M.flat_one, ← Complex.coe_smul,
    Matrix.det_smul, Matrix.det_one, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re,
    ← Real.rpow_natCast_mul hs, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  congr 1
  have hn : (M.n : ℝ) ≠ 0 := by exact_mod_cast M.n_pos.ne'
  field_simp
variable (M : ModeAlg)

variable {A B J : Type} [Fintype J]
variable (ε t D : ℝ) (X : M.Sq A) (F : M.Rect A J) (s : ℝ)
    (P : M.Sq J) (U : M.Rect B J) (r : ℝ)

/-- Joint response target on `J ⊕ J`, before expanding individuals. -/
def target (J : Type) : M.Sq (J ⊕ J) :=
  M.attach ((r+ε) • M.eye _) ((t*r) • M.eye _) ((t^2*r) • M.eye _)

section
variable {ε t r}

lemma schur_target (ht : t ≠ 0) (hr : r ≠ 0) :
    M.schur ((r+ε) • M.eye J) ((t*r) • M.eye J) ((t^2*r) • M.eye J) = ε • M.eye J := by
  rw [schur, M.pd_eye.inv_smul (by simp [ht, hr]), M.inv_eye, conjTranspose_smul,
    M.conjTranspose_eye, star_trivial, Matrix.mul_smul, Matrix.mul_smul,
    M.mul_eye, Matrix.smul_mul, M.mul_eye]
  match_scalars; field_simp; ring

lemma schur_target_left (h : r+ε ≠ 0) :
    M.schur ((t^2*r) • M.eye J) ((t*r) • M.eye J)ᴴ ((r+ε) • M.eye J) =
      (t^2*r*ε/(r+ε)) • M.eye J := by
  rw [schur, M.pd_eye.inv_smul h, M.inv_eye, conjTranspose_conjTranspose,
    conjTranspose_smul, M.conjTranspose_eye, star_trivial, Matrix.mul_smul,
    Matrix.mul_smul, M.mul_eye, Matrix.smul_mul, M.mul_eye]
  match_scalars; field_simp; ring

lemma pd_target (hε : 0 < ε) (ht : t ≠ 0) (hr : 0 < r) :
    M.PD (M.target ε t r J) := by
  rw [target, M.pd_attach, M.schur_target ht hr.ne']
  exact ⟨M.pd_eye.smul (by positivity), M.pd_eye.smul hε⟩

lemma det_target (hε : 0 < ε) (ht : t ≠ 0) (hr : 0 < r) :
    M.det (M.target ε t r J) = (t^2*r*ε)^(M.a * Fintype.card J) := by
  have h := M.pd_target (J := J) hε ht hr
  rw [target] at *
  rw [h.det_attach, M.schur_target ht hr.ne', M.det_scalar _ (by positivity),
    M.det_scalar _ hε.le, Real.mul_rpow (by positivity) hε.le]

end

lemma inflate_target :
    M.inflate (M.box U (M.eye _)) 1 (M.target ε t r J) =
      M.attach (M.eye _ + (r+ε-1) • (U*Uᴴ)) ((t*r) • U) ((t^2*r) • M.eye _) := by
  rw [target, M.inflate_attach, M.inflate_eye, inflate, ← sub_smul, map_smul, sandwich_apply,
    M.mul_eye, M.conjTranspose_eye, M.mul_eye, Matrix.mul_smul, M.mul_eye, one_smul]

variable [Fintype A] [Fintype B]
local notation "Q" => M.entry ((@Sum.inl (A ⊕ B) J) ∘ Sum.inr)
local notation "R" => M.pins (@Sum.inr (A ⊕ B) J)
local notation "Y" => M.pre ε t D X F s P U r

lemma cross_pre : Qᴴ * Y * R = -((t*r) • U) := by
  rw [pins, Matrix.mul_smul, ← M.submatrix_eq_mul]
  have e : (Y).submatrix (Sum.inl ∘ Sum.inr) Sum.inr =
      (2:ℝ) • t • (-r) • U := rfl
  rw [e]
  module

lemma diag_pre : Qᴴ * Y * Q = M.cushion ε D U r := by
  rw [← M.submatrix_eq_mul]; rfl

/-- Formal joint response with individual self block of coefficient D+1.
One may adjust the individual diagonal at the point of use (e.g. if
effective width uses a shifted convention). -/
lemma joint_pre (h : (Y).IsHermitian) :
    M.attach ((D+1) • M.eye _) 0 (M.eye _) -
        (fromCols Q R)ᴴ * Y * fromCols Q R =
      M.inflate (M.box U (M.eye _)) 1 (M.target ε t r J) := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromRows_mul, fromRows_mul_fromCols, M.inflate_target]
  have e : (Qᴴ * Y * R)ᴴ = Rᴴ * Y * Q := by simp [h.eq, Matrix.mul_assoc]
  rw [← e, ← attach, ← M.attach_sub, M.diag_pre, M.cross_pre, zero_sub, neg_neg,
      ← resp, M.resp_pre, cushion]
  congr 1
  module

lemma single_pre :
    (D+1) • M.eye _ - Qᴴ * Y * Q =
      M.eye _ + (r+ε-1) • (U*Uᴴ) := by
  rw [M.diag_pre, cushion]
  module

lemma single_post :
    (D+1) • M.eye _ - Qᴴ * M.post ε t D X F s P U r * Q =
      M.eye _ + (ε-1) • (U*Uᴴ) := by
  rw [← M.submatrix_eq_mul]
  change (D+1) • M.eye _ - M.cushion ε D U 0 = _
  rw [cushion]
  module

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

/-! ## Restore

Restore variation after a block decrement on old anchors, using
temporary spread expansion. This is pointwise in the old state
`X` (which can itself vary).
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix Filter Topology

variable (M : ModeAlg) {A J : Type}
variable (X : M.Sq A) (F : M.Rect A J) (t : ℝ)

def restore := M.spread X (t • F) (t^2 • M.eye _)

variable {M X F}

lemma Split.restore {L : Type} {a : A → L} {j : J → L}
    (h : M.Split a a X) (hf : M.Split a j F) :
    M.Split (Sum.elim a j) (Sum.elim a j) (M.restore X F t) :=
  h.attach ((hf.smul _).smul _) (((M.split_eye j).sub ((M.split_eye j).smul _)).smul _)

variable [Fintype A] [Fintype J] {p : A → Bool}

lemma Above.restore (h : M.Above X p) (F : M.Rect A J) :
    ∀ᶠ t in 𝓝 (0:ℝ), M.Above (M.restore X F t) (Sum.elim p (fun _ => false)) := by
  simpa [ModeAlg.restore] using h.small_spread F 1

variable (M X F)

lemma resp_restore :
    M.resp (M.restore X F t) (M.pins Sum.inr) = t^2 • M.eye _ :=
  M.resp_spread ..

variable {t}

lemma install_restore (h : t ≠ 0) :
    M.install (M.restore X F t) (M.pins Sum.inr) =
      M.attach (X + F*Fᴴ) ((2/t) • F) ((4*((t^2)⁻¹-1)) • M.eye _) := by
  rw [restore, M.install_spread_scalar _ _ (by positivity),
    conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul t, ← sq, inv_smul_smul₀ (by positivity : t^2 ≠ 0), smul_smul]
  rw [show 2/t^2*t = 2/t by field_simp]

variable {M X}

lemma Above.eventually_attach (h : M.Above X p) {Y : M.Sq J} (hy : Y.IsHermitian)
    (q : J → Bool) :
    ∀ᶠ r : ℝ in atTop, M.Above (M.attach X F (r • M.eye _ + Y)) (Sum.elim p q) := by
  filter_upwards [h.diff.eventually_attach F (hy.sub (M.hermitian_floor q))] with r hr
  rwa [Above, M.floor_sumElim, ← M.attach_sub, sub_zero, add_sub_assoc, add_comm]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
