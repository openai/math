module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Fourier
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Moves
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Localization and path simulation in one slot

Peel the kernel: remove an exponential wave corresponding to one
logarithm. Under small integer shifts the peeled kernel is unchanged on
most columns, after a change of basis `V` depending on the variable.
Thus we may replace the kernel using an appropriate average up to a
low-rank error: even after transformation shift errors can be routed
through the indices of the boundary columns, paired with an evaluation
index and the register.

By Fourier averaging we can further replace by a short sum of waves,
up to a small analytic error that is still small after transformation.
Waves transform exactly to blocks on the corresponding paths. Finally
partition into residue intervals to perfectly frame the paths, up to a
second low-rank error.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel

open Matrix MatrixApprox Fourier

variable {Z : Type} [Fintype Z] [DecidableEq Z]
  {n m K L R : ℕ}

abbrev fringe (L : ℕ) (j : Fin m) : Prop := j.val < L ∨ m ≤ j.val + L

theorem card_fringe (m L : ℕ) : Fintype.card {j : Fin m // fringe L j} ≤ 2 * L := by
  let f (j : Fin m) := if j.val < L then j.val else 2 * L - (m - j.val)
  have hf (j : Fin m) (h : fringe L j) : f j < 2 * L := by
    unfold fringe at h
    unfold f
    split <;> omega
  refine (Fintype.card_le_of_injective
    (fun (j : {j : Fin m // fringe L j}) => (⟨f j, hf j j.property⟩ : Fin (2 * L))) ?_).trans_eq
    (Fintype.card_fin _)
  rintro ⟨j,hj⟩ ⟨k,hk⟩ h
  have h' : f j = f k := congrArg Fin.val h
  apply Subtype.ext
  change j = k
  unfold fringe at hj hk
  unfold f at h'
  split_ifs at h' <;> omega

/-! ### Local coordinates on residues -/

def digit (R : ℕ) (j : ZMod n) : ℤ := j.val % R

theorem abs_digit (hR : 0 < R) (j : ZMod n) : |digit R j| < R := by
  have h : (0:ℤ) < R := by positivity
  rw [digit, abs_of_nonneg (Int.emod_nonneg _ h.ne')]
  exact Int.emod_lt_of_pos _ h

section

variable [NeZero n] [NeZero R]

abbrev bad (K R : ℕ) [NeZero R] (j : ZMod n) : Prop :=
  fringe K ⟨j.val, j.val_lt⟩ ∨
  fringe K ⟨j.val % R, Nat.mod_lt _ (NeZero.pos R)⟩

theorem card_bad (K : ℕ) :
    Fintype.card {j : ZMod n // bad K R j} ≤ 2*K + 2*K * (n/R+1) := by
  rw [Fintype.card_subtype]
  unfold bad
  rw [Finset.filter_or]
  refine (Finset.card_union_le ..).trans (Nat.add_le_add ?_ ?_)
  · rw [← Fintype.card_subtype]
    refine le_trans ?_ (card_fringe n K)
    refine Fintype.card_le_of_injective
      (fun j => ⟨⟨j.val.val,j.val.val_lt⟩,j.property⟩) ?_
    intro i j h
    exact Subtype.ext (ZMod.val_injective n (congrArg (fun x => x.val.val) h))
  · rw [← Fintype.card_subtype]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (card_fringe R K))
    let q (j : ZMod n) : Fin (n/R+1) := ⟨j.val / R, Nat.lt_succ_of_le
      (Nat.div_le_div_right j.val_lt.le)⟩
    suffices _ from (Fintype.card_le_of_injective
      (fun j => ((⟨_,j.property⟩, q j.val) : {i : Fin R // fringe K i} × Fin (n/R+1)))
      this).trans_eq (by simp)
    intro i j h
    have h₁ : i.val.val % R = j.val.val % R := congrArg (fun x => x.1.val.val) h
    have h₂ : i.val.val / R = j.val.val / R := congrArg (fun x => x.2.val) h
    refine Subtype.ext (ZMod.val_injective n ?_)
    rw [← Nat.mod_add_div i.val.val R, h₁, h₂, Nat.mod_add_div]

theorem digit_sub {j k : ZMod n} (hk : ¬ bad K R k) {b : ℤ} (hb : b ∈ band K)
    (h : j-k = b) : digit R j - digit R k = b := by
  simp only [bad, fringe, not_or, not_lt, not_le] at hk
  rw [Finset.mem_Icc] at hb
  have hval : (j.val:ℤ) = b + k.val := by
    have : j = ((b + k.val:ℤ):ZMod n) := by simp [sub_eq_iff_eq_add.mp h]
    rw [this, ZMod.val_intCast, Int.emod_eq_of_lt] <;> omega
  rw [digit, hval, ← Int.add_emod_emod, digit, ← Int.natCast_mod, Int.emod_eq_of_lt]
    <;> omega

end

/-! ### Realization on all slots -/

open Complex (exp)
open Mobile (refHom)

def target (l : ℂ) (j k : ZMod n) : ℂ :=
  exp (l/n) * refHom (tateChar n (j-k))

theorem target_pow [NeZero n] (l : ℂ) (j k : ZMod n) :
    target l j k ^ n = exp l := by
  rw [target, mul_pow, ← map_pow, tateChar_pow, map_one, mul_one,
    ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

theorem target_eq_iff [NeZero n] (l : ℂ) (j k : ZMod n) (b : ℤ) :
    target l j k = exp (periodShift l b / n) ↔ j-k = b := by
  have : exp (tatePeriod * b / n) = refHom (tateChar n b) := by
    rw [tateChar_intCast, map_zpow₀, show refHom (tateRoot n) = exp (tatePeriod / n) from
      coe_tateRoot n, ← Complex.exp_int_mul]
    ring_nf
  rw [target, periodShift, add_div, Complex.exp_add, this,
    mul_right_inj' (Complex.exp_ne_zero _), refHom.injective.eq_iff, (injective_tateChar n).eq_iff]

theorem weight_split (l : ℂ) (j k : ZMod n) (a : Fin n) :
    weight (target l j k) a =
      weight (target l j 0) a * refHom (tateChar n k)^a.val := by
  simp only [weight, target, sub_zero, AddChar.map_sub_eq_div, map_div₀]
  rw [← mul_div_assoc, inv_div, div_eq_mul_inv _ (exp _ * _), mul_pow]
  ring

abbrev Modes (m : ℕ) := Matrix (Fin m) (Fin m) Entire

variable (F : Flow Z)

def realize (n : ℕ) (l : ℂ) (A : Modes m) : Blocks (Slot n m) Z ℂ := fun j k =>
  transform F n (target l j.1 k.1) (A j.2 k.2)

theorem realize_sub (n : ℕ) (l : ℂ) (A B : Modes m) :
    flat (realize F n l A) - flat (realize F n l B) = flat (realize F n l (A-B)) := by
  ext; simp [flat, realize]

theorem rank_realize [NeZero n] (l : ℂ) {T : Type} [Fintype T]
    (A : Matrix (Fin m) T Entire) (B : Matrix T (Fin m) Entire) :
    LowRank ((n:ℝ) * Fintype.card T * Fintype.card Z) (flat (realize F n l (A*B))) := by
  let X := Matrix.of fun (i : Slot n m × Z) (q : Fin n × T × Z) =>
    weight (target l i.1.1 0) q.1 *
      F.eval (coord q.1) (A i.1.2 q.2.1) i.2 q.2.2
  let Y := Matrix.of fun (q : Fin n × T × Z) (j : Slot n m × Z) =>
    refHom (tateChar n j.1.1)^q.1.val *
      F.eval (coord q.1) (B q.2.1 j.1.2) q.2.2 j.2
  suffices flat (realize F n l (A*B)) = X * Y by
    rw [this]
    exact (LowRank.mul X Y).mono (by simp [mul_assoc])
  ext i j
  simp only [flat, of_apply, realize, transform_eq, Matrix.sum_apply, Matrix.mul_apply, map_sum,
    Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, Fintype.sum_prod_type, X, Y]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [weight_split]
  ring

theorem small_realize [NeZero n] {l : ℂ} {A : Modes m} {B h : ℝ}
    (hb : ∀ x : ℂ, ‖x‖ ≤ 2 → ∀ i j, ‖ev x (A i j)‖ ≤ B)
    (he : Real.exp ‖l‖ * (B * F.evalCost) ≤ Real.exp h) :
    MatSmall h (flat (realize F n l A)) := by
  intro i j
  refine (norm_transform_le _ (Real.one_le_exp (norm_nonneg _)) (target_pow ..) ?_
    (fun x hx => hb x hx i.1.2 j.1.2) i.2 j.2).trans he
  rw [← Complex.exp_neg, Complex.norm_exp, Real.exp_le_exp, ← norm_neg l]
  exact Complex.re_le_norm _

theorem path_wave [NeZero n] (l : ℂ) (b : ℤ) (j k : ZMod n) :
    transform F n (target l j k) (wave (periodShift l b)) =
      if j-k = b then F.step (periodShift l b) else 0 := by
  rw [transform_wave _ (by rw [target_pow, exp_periodShift])]
  simp only [target_eq_iff]

def pathKernel (m : ℕ) (l : ℂ) (b : ℤ) : Modes m :=
  wave (periodShift l b) • (1 : Modes m)

theorem realize_path [NeZero n] (l : ℂ) (b : ℤ) :
    realize F n l (pathKernel m l b) = pureSlot F l b := by
  funext j k
  have he : j = rot 1 b k ↔ j.1 - k.1 = b ∧ j.2 = k.2 := by
    simp [Prod.ext_iff, rot, sub_eq_iff_eq_add]
  by_cases h : j.2 = k.2 <;>
    simp [pureSlot, realize, pathKernel, he, h, path_wave, ite_smul]

/-- Original arithmetic blocks at the reference marking. -/
def actual (n m : ℕ) (l : ℂ) (Q : Polynomial ℂ) : Blocks (Slot n m) Z ℂ :=
  realize F n l (kernel m (exp l) Q)

theorem actual_apply (l : ℂ) (Q : Polynomial ℂ) (j k : Slot n m) :
    actual F n m l Q j k =
      block F n (exp l) Q (target l j.1 k.1) j.2 k.2 :=
  transform_kernel ..

/-! ### The rank correction -/

def atX (x : ℂ) (A : Modes m) := A.map (ev x)

@[simp] theorem atX_mul (x : ℂ) (A B : Modes m) :
    atX x (A*B) = atX x A * atX x B := Matrix.map_mul

@[simp] theorem atX_one (x : ℂ) : atX x (1 : Modes m) = 1 := by simp [atX]

theorem atX_ext {A B : Modes m} (h : ∀ x, atX x A = atX x B) : A = B :=
  Matrix.ext fun i j => Entire.ext fun x => congrArg (fun M => M i j) (h x)

def modal (m : ℕ) (p : Polynomial ℂ) : Modes m :=
  .of fun i j => Entire.poly (cardinal i (p+j.val))

@[simp] theorem atX_modal (x : ℂ) (p : Polynomial ℂ) :
    atX x (modal m p) = V m (p.eval x) := by
  ext; simp [atX, modal, eval_cardinal, V]

theorem rank_fringe [NeZero n] (l : ℂ) {A : Modes m}
    (h : ∀ x i j, ¬ fringe L j → (atX x A * V m x) i j = 0) :
    LowRank ((n:ℝ) * (2*L) * Fintype.card Z) (flat (realize F n l A)) := by
  let B := A * modal m Polynomial.X
  let C := modal m (-Polynomial.X)
  have hz (i j : Fin m) (hj : ¬ fringe L j) : B i j = 0 := by
    refine Entire.ext fun x => ?_
    rw [map_zero]
    change atX x (A * modal m Polynomial.X) i j = 0
    rw [atX_mul, atX_modal, Polynomial.eval_X]
    exact h x i j hj
  have he : A = B * C := by
    exact atX_ext fun x => by simp [B, C, mul_assoc, V_inv]
  let e : {j : Fin m // fringe L j} → Fin m := Subtype.val
  have he' : A = (B.submatrix id e) * (C.submatrix e id) := by
    rw [he]
    ext i k
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fringe L)]
    suffices (∑ j : {j : Fin m // ¬ fringe L j}, B i j * C j k) = 0 by
      rw [this, add_zero]
      rfl
    exact Finset.sum_eq_zero fun j _ => by rw [hz i j j.property, zero_mul]
  rw [he']
  refine (rank_realize ..).mono ?_
  gcongr
  exact_mod_cast card_fringe m L

variable {E : ℝ}

section

variable (w : Averager L K E) (l : ℂ) (Q : Polynomial ℂ)

theorem peeled_diff (i j : Fin m) :
    Differentiable ℂ (fun x => peeled m l Q x i j) := by
  simp only [peeled, Matrix.smul_apply, smul_eq_mul, ← kernel_eval]
  exact (by fun_prop : Differentiable ℂ (fun x => exp (-l*x))).mul (Entire.diff _)

def averaged (m : ℕ) : Modes m :=
  Matrix.of fun i j =>
    wave l * ⟨average L w.w (fun x => peeled m l Q x i j), by
      change Differentiable ℂ _
      unfold average
      exact Differentiable.fun_sum fun _ _ =>
        (w.diff _).mul ((peeled_diff l Q i j).comp (differentiable_id.add_const _))⟩

theorem ev_averaged (x : ℂ) (i j : Fin m) :
    ev x (averaged w l Q m i j) =
      exp (l*x) * average L w.w (fun y => peeled m l Q y i j) x := rfl

theorem atX_averaged (x : ℂ) :
    atX x (averaged w l Q m) =
      exp (l*x) • (∑ i ∈ Finset.range L, w.w i x • peeled m l Q (x + offset L i)) := by
  ext; simp [atX, ev_averaged, average, Matrix.sum_apply]

theorem atX_kernel (x : ℂ) :
    atX x (kernel m (exp l) Q) = exp (l*x) • peeled m l Q x := by
  rw [peeled, smul_smul, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_smul]
  exact Matrix.ext fun _ _ => kernel_eval ..

theorem averaged_column (x : ℂ) (i j : Fin m) (hj : ¬ fringe L j) :
    (atX x (averaged w l Q m) * V m x) i j = (atX x (kernel m (exp l) Q) * V m x) i j := by
  rw [atX_averaged, atX_kernel, smul_mul_assoc, smul_mul_assoc, Matrix.smul_apply,
    Matrix.smul_apply]
  congr 1
  rw [Finset.sum_mul, Matrix.sum_apply]
  trans (∑ a ∈ Finset.range L, w.w a x) • (peeled m l Q x * V m x) i j
  · rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [smul_mul_assoc, Matrix.smul_apply, peeled_shift]
    have := abs_le.mp (offset_le ha)
    unfold fringe at hj
    constructor <;> omega
  · rw [w.total, one_smul]

end

/-! ### Short-wave kernels -/

def waves (K : ℕ) (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ) : Modes m :=
  .of fun i j => ∑ b ∈ band K, c i j b • wave (periodShift l b)

theorem ev_waves (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ) (i j : Fin m) (x : ℂ) :
    ev x (waves K l c i j) = exp (l*x) * ∑ b ∈ band K, c i j b * freq b x := by
  rw [waves, of_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [map_smul, ev_wave, periodShift, add_mul, Complex.exp_add, smul_eq_mul, freq]
    ring

theorem approx_waves (w : Averager L K E) (l : ℂ) (Q : Polynomial ℂ) {B : ℝ}
    (hb : ∀ x : ℂ, ‖x‖ ≤ L → ∀ i j, ‖peeled m l Q x i j‖ ≤ B) :
    ∃ c : Fin m → Fin m → ℤ → ℂ, ∀ x : ℂ, ‖x‖ ≤ 2 → ∀ i j,
      ‖ev x ((averaged w l Q m - waves K l c) i j)‖ ≤ Real.exp (‖l‖ * 2) * (B * E) := by
  choose p hp he using fun i j : Fin m => w.approx B _ (peeled_diff l Q i j)
    (fun x hx => hb x hx i j)
  choose c hc using hp
  refine ⟨c, fun x hx i j => ?_⟩
  rw [Matrix.sub_apply, map_sub, ev_averaged, ev_waves, ← mul_sub, ← hc, norm_mul,
      Complex.norm_exp]
  refine mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_))
    (he i j x hx) (norm_nonneg _) (Real.exp_pos _).le
  rw [norm_mul]
  gcongr

theorem near_waves [NeZero n] (w : Averager L K E) (l : ℂ) (Q : Polynomial ℂ) {B h : ℝ}
    (hb : ∀ x : ℂ, ‖x‖ ≤ L → ∀ i j, ‖peeled m l Q x i j‖ ≤ B)
    (he : Real.exp ‖l‖ * (Real.exp (‖l‖ * 2) * (B * E) * F.evalCost) ≤ Real.exp h) :
    ∃ c, Near ((n:ℝ) * (2*L) * Fintype.card Z) h
      (flat (actual F n m l Q)) (flat (realize F n l (waves K l c))) := by
  obtain ⟨c,hc⟩ := approx_waves w l Q hb
  refine ⟨c, (Near.of_corrected
    (C := flat (realize F n l (averaged w l Q m))) ?_ ?_).symm⟩
  · rw [← neg_sub, realize_sub]
    exact (small_realize F hc he).neg
  · rw [actual, realize_sub]
    apply rank_fringe
    intro x i j hj
    have hsub (A B : Modes m) : atX x (A-B) = atX x A - atX x B := by
      ext; simp [atX]
    rw [hsub, sub_mul, Matrix.sub_apply, averaged_column _ _ _ _ _ _ hj, sub_self]

/-! ### Frame the waves -/

def coeffMat (K R : ℕ) (c : Fin m → Fin m → ℤ → ℂ) :
    Matrix (Slot n m) (Slot n m) ℂ :=
  Matrix.of fun j k =>
    ∑ b ∈ band K,
      if j.1 - k.1 = b ∧ digit R j.1 - digit R k.1 = b then c j.2 k.2 b else 0

theorem coherent_coeffMat (K R : ℕ) (c : Fin m → Fin m → ℤ → ℂ) :
    coherent (digit R) (coeffMat (n := n) K R c) := by
  intro j k h
  rw [coeffMat, Matrix.of_apply] at h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at hb
  next he => rw [← Int.cast_sub, he.2, he.1]
  next => contradiction

theorem on_frame [NeZero n] [NeZero R] (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ)
    (j k : Slot n m) (hk : ¬ bad K R k.1) :
    realize F n l (waves K l c) j k =
      localSlot F l (digit R) (coeffMat K R c) j k := by
  rw [realize, waves, Matrix.of_apply, map_sum,
      localSlot, coeffMat, Matrix.of_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_smul, path_wave]
  by_cases h : j.1 - k.1 = b
  · simp [h, digit_sub hk hb h]
  · simp [h]

theorem bad_le [NeZero n] [NeZero R] (hR : R ≤ n)
    {e : ℝ} (hK : 6 * (K:ℝ) ≤ e * R) :
    (Fintype.card {j : ZMod n // bad K R j} : ℝ) ≤ e * n := by
  rw [← mul_le_mul_iff_left₀ (by exact_mod_cast NeZero.pos R : (0:ℝ) < R)]
  calc
    _ ≤ 6 * (K:ℝ) * n := by
      norm_cast
      calc
        _ ≤ (2*K + 2*K * (n/R+1)) * R := by gcongr; exact card_bad K
        _ = 2*K * (2*R + n/R*R) := by ring
        _ ≤ 2*K * (2*n + n) := by gcongr; exact Nat.div_mul_le_self _ _
        _ = _ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq (by ring)

theorem lowRank_cut [NeZero n] [NeZero R] (hR : R ≤ n) {e : ℝ} (hK : 6 * (K:ℝ) ≤ e * R)
    (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ) :
    LowRank (e * Fintype.card (Slot n m × Z))
      (flat (realize F n l (waves K l c)) -
        flat (localSlot F l (digit R) (coeffMat K R c))) := by
  refine (LowRank.of_cols (fun k => bad K R k.1.1) ?_).mono ?_
  · rintro ⟨j,z⟩ ⟨k,z'⟩ h
    rw [Matrix.sub_apply, flat, flat, Matrix.of_apply, Matrix.of_apply, on_frame _ _ _ _ _ h,
      sub_self]
  · let f : {k : Slot n m × Z // bad K R k.1.1} ≃ ({j : ZMod n // bad K R j} × Fin m) × Z :=
      { toFun := fun ⟨((j,i),z), h⟩ => ((⟨j,h⟩,i),z)
        invFun := fun ((⟨j,h⟩,i),z) => ⟨((j,i),z),h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr f]
    simp only [Slot, Fintype.card_prod, ZMod.card, Nat.cast_mul, ← mul_assoc]
    gcongr
    exact bad_le hR hK

/-- At unit parameters (peeled norm bound `B`, which here can be
arbitrary), the arithmetic matrix in one slot is approximately
framed by small translations. -/
theorem localization [NeZero n] [NeZero R] (w : Averager L K E)
    (l : ℂ) (Q : Polynomial ℂ) {B h e : ℝ} (hR : R ≤ n)
    (hL : 4 * (L:ℝ) ≤ e * m) (hK : 12 * (K:ℝ) ≤ e * R)
    (hb : ∀ x : ℂ, ‖x‖ ≤ L → ∀ i j, ‖peeled m l Q x i j‖ ≤ B)
    (he : Real.exp ‖l‖ * (Real.exp (‖l‖ * 2) * (B * E) * F.evalCost) ≤ Real.exp h) :
    ∃ U, coherent (digit R) U ∧
      Near (e * Fintype.card (Slot n m × Z)) h
        (flat (actual F n m l Q)) (flat (localSlot F l (digit R) U)) := by
  obtain ⟨c,hc⟩ := near_waves F (n := n) w l Q hb he
  refine ⟨_, coherent_coeffMat K R c, (hc.trans_lowRank
    (lowRank_cut F hR (e := e/2) (by linarith) l c)).mono ?_ le_rfl⟩
  rw [← sub_nonneg]
  simp only [Slot, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_mul]
  linear_combination (n:ℝ) * (Fintype.card Z : ℝ) / 2 * hL

/-! ### Kernel estimates and simulation of a prescribed path -/

local notation "ex" => Real.exp

theorem expPoly_error (t : ℕ) (a z : ℂ) :
    ‖(expPoly t a).eval z - exp (a*z)‖ ≤ ex (-t + 4*‖a*z‖) := by
  let f (j : ℕ) := if j < t then (a*z)^j / j.factorial else 0
  have hp : HasSum f ((expPoly t a).eval z) := by
    suffices (expPoly t a).eval z = ∑ j ∈ Finset.range t, f j by
      rw [this]
      exact hasSum_sum_of_ne_finset_zero (fun _ hj => ite_eq_right (mt Finset.mem_range.mpr hj))
    rw [expPoly, eval_pref]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold f
    rw [ite_eq_left (Finset.mem_range.mp hj), mul_pow]
    ring
  rw [Complex.exp_eq_exp_ℂ, Real.exp_add, Real.exp_eq_exp_ℝ]
  refine (hp.sub (NormedSpace.expSeries_div_hasSum_exp (a*z))).norm_le_of_bounded
    ((NormedSpace.expSeries_div_hasSum_exp (4*‖a*z‖)).mul_left (NormedSpace.exp (-(t:ℝ))))
    (fun j => ?_)
  rw [← Real.exp_eq_exp_ℝ]
  unfold f
  split
  · rw [sub_self, norm_zero]; positivity
  next h =>
    rw [zero_sub, norm_neg, norm_div, norm_pow, Complex.norm_natCast,
      mul_pow (4:ℝ), ← mul_div_assoc, ← mul_assoc]
    gcongr
    refine le_mul_of_one_le_left (by positivity) ?_
    have h1 : ex 1 ≤ 4 := by
      have h' : ex (1/2) ≤ 2 :=
        (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
      rw [show (1:ℝ) = 1/2 + 1/2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1/2)]
    rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_one,
      ← mul_one (t:ℝ), Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 t).trans
      (pow_le_pow_right₀ (by norm_num) (not_lt.mp h))

variable {x α : ℂ}

theorem norm_node (hx : ‖x‖ ≤ m) (j : Fin m) :
    ‖x+j.val‖ ≤ 2 * m := by
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_natCast, two_mul]
  exact add_le_add hx (by exact_mod_cast j.isLt.le)

theorem small_V (hx : ‖x‖ ≤ m) : MatSmall (6*m) (V m x) := by
  intro i j
  exact (norm_cardinal i _).trans (Real.exp_le_exp.mpr (by linarith [norm_node hx j]))

theorem norm_eigenPow {s : ℝ} (hs : 0 ≤ s) (hα : ‖α⁻¹‖ ≤ ex s) (j : Fin m) :
    ‖α⁻¹ ^ j.val‖ ≤ ex (m*s) := by
  rw [norm_pow, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) hα _).trans
    (pow_le_pow_right₀ (Real.one_le_exp hs) j.isLt.le)

theorem dataset_error (hx : ‖x‖ ≤ m) {Q : Polynomial ℂ} {y : ℂ} {a : ℝ}
    (h : ∀ j : Fin m, ‖eig α Q x j - y‖ ≤ ex a) :
    MatSmall (a + 13*m) (dataset m α Q x - y • 1) := by
  intro i k
  rw [dataset_sub]
  refine (norm_sum_le_exp (fun j => norm_mul_le_exp
    (norm_mul_le_exp (small_V hx i j) (h j))
    (small_V ((norm_neg _).trans_le hx) j k))).trans ?_
  rw [Fintype.card_fin, Real.exp_le_exp]
  linarith [Real.log_le_self (show (0:ℝ) ≤ m by positivity)]

theorem small_dataset {t d : ℕ} {p : Fin t → ℂ} {s A : ℝ} (hs : 0 ≤ s)
    (hα : ‖α⁻¹‖ ≤ ex s) (hd : (d:ℝ) ≤ ex A) (hp : Mobile.UnitBound p) (hx : ‖x‖ ≤ m) :
    MatSmall (A + 3*t + (17+s)*m) (dataset m α (param d p) x) := by
  let a := m*s + (A + ((t:ℝ) + (0 + 2*(2*m + t))))
  rw [show A + 3*t + (17+s)*m = a + 13*m by unfold a; ring]
  rw [← sub_zero (dataset _ _ _ _), ← zero_smul ℂ (1 : Matrix (Fin m) (Fin m) ℂ)]
  apply dataset_error hx
  intro j
  rw [eig, sub_zero, param, Polynomial.eval_mul, Polynomial.eval_C]
  apply norm_mul_le_exp (norm_eigenPow hs hα j)
  apply norm_mul_le_exp ((Complex.norm_natCast d).trans_le hd)
  refine (norm_interp_eval (a := 0) (fun i => by simpa using hp i) _).trans ?_
  gcongr
  exact norm_node hx j

theorem norm_exp_inv {s : ℝ} {l : ℂ} (hl : ‖l‖ ≤ s) : ‖(exp l)⁻¹‖ ≤ ex s := by
  rw [← Complex.exp_neg]
  exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by simpa using hl))

theorem small_peeled {t d : ℕ} {p : Fin t → ℂ} {s A : ℝ}
    {l : ℂ} (hl : ‖l‖ ≤ s) (hd : (d:ℝ) ≤ ex A) (hp : Mobile.UnitBound p) (hx : ‖x‖ ≤ m) :
    MatSmall (s*m + (A + 3*t + (17+s)*m)) (peeled m l (param d p) x) := by
  intro i j
  rw [peeled, Matrix.smul_apply, smul_eq_mul]
  have hs : 0 ≤ s := (norm_nonneg _).trans hl
  refine norm_mul_le_exp ?_ (small_dataset hs (norm_exp_inv hl) hd hp hx i j)
  refine (Complex.norm_exp_le_exp_norm _).trans ?_
  rw [norm_mul, norm_neg, Real.exp_le_exp]
  gcongr

theorem small_block [NeZero n] {t d : ℕ} {p : Fin t → ℂ} {s A : ℝ} (hs : 0 ≤ s)
    (hm : 2 ≤ (m:ℝ)) (hc : F.evalCost ≤ ex m)
    (hα : ‖α⁻¹‖ ≤ ex s) {y : ℂ} (hy : y^n = α) (hd : (d:ℝ) ≤ ex A)
    (hp : Mobile.UnitBound p) (i j : Fin m) :
    MatSmall (s + ((A + 3*t + (17+s)*m) + m)) (block F n α (param d p) y i j) := by
  rw [← transform_kernel]
  intro z z'
  refine (norm_transform_le F (Real.one_le_exp hs) hy hα (fun x hx => by
      rw [kernel_eval]
      exact small_dataset hs hα hd hp (hx.trans hm) i j) z z').trans ?_
  rw [Real.exp_add s, Real.exp_add _ (m:ℝ)]
  gcongr

theorem eig_error {s : ℝ} {a : ℂ} (ha : ‖a‖ ≤ s) (hx : ‖x‖ ≤ m) (t : ℕ) (j : Fin m) :
    ‖eig (exp a) (expPoly t a) x j - exp (a*x)‖ ≤ ex (-t + 9*s*m) := by
  have h : exp (a*x) = (exp a)⁻¹ ^ j.val * exp (a*(x+j.val)) := by
    rw [mul_add, Complex.exp_add, mul_comm a (j.val:ℂ), Complex.exp_nat_mul,
      inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)), mul_one]
  rw [eig, h, ← mul_sub]
  have hs := (norm_nonneg _).trans ha
  rw [show -t + 9*s*m = m*s + (-t + 4*(s*(2*m))) by ring]
  refine norm_mul_le_exp (norm_eigenPow hs (norm_exp_inv ha) j)
    ((expPoly_error ..).trans ?_)
  rw [norm_mul]
  gcongr
  exact norm_node hx _

theorem ev_pathKernel (l : ℂ) (b : ℤ) (x : ℂ) (i j : Fin m) :
    ev x (pathKernel m l b i j) = (exp (periodShift l b * x) • (1 : Matrix _ _ ℂ)) i j := by
  by_cases h : i = j <;> simp [h, pathKernel]

/-- Simulate the path of winding `b` in one coordinate using suitable kernel parameters. -/
theorem good_path [NeZero n] {s : ℝ} {l : ℂ} {b : ℤ} (hl : ‖l‖ ≤ s)
    (hb : ‖periodShift l b‖ ≤ s) (hm : 2 ≤ (m:ℝ)) (hc : F.evalCost ≤ ex m) (t : ℕ) :
    Near 0 (s + ((-t + 9*s*m + 13*m) + m))
      (flat (actual F n m l (expPoly t (periodShift l b)))) (flat (pureSlot F l b)) := by
  apply MatSmall.near
  rw [actual, ← realize_path, realize_sub]
  refine small_realize (B := ex (-t + 9*s*m + 13*m)) F ?_ ?_
  · intro x hx i j
    rw [Matrix.sub_apply, map_sub, kernel_eval, ev_pathKernel,
      ← exp_periodShift l b, ← Matrix.sub_apply]
    exact dataset_error (hx.trans hm) (eig_error hb (hx.trans hm) t) i j
  · rw [Real.exp_add s, Real.exp_add _ (m:ℝ)]
    have : 0 ≤ F.evalCost := zero_le_one.trans F.evalCost_ge
    gcongr

theorem small_step {s D : ℝ} {a : ℂ} (ha : ‖a‖ ≤ s) (hc : F.evalCost ≤ ex D) :
    MatSmall (s*2 + D) (F.step a) := by
  have : F.step a = F.eval 0 (wave a) := by simp [Flow.eval_wave]
  rw [this]
  intro i j
  rw [Real.exp_add]
  refine (F.norm_eval_le (b := ex (s*2)) (by simp) ?_ i j).trans
    (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)
  intro y hy
  rw [ev_wave]
  have hs : 0 ≤ s := (norm_nonneg _).trans ha
  exact (Complex.norm_exp_le_exp_norm _).trans (by rw [norm_mul]; gcongr)

theorem small_path {s D : ℝ} {l : ℂ} {b : ℤ} (hb : ‖periodShift l b‖ ≤ s)
    (hc : F.evalCost ≤ ex D) :
    MatSmall (s*2 + D) (flat (pureSlot (n := n) (m := m) F l b)) := by
  intro i j
  rw [flat, Matrix.of_apply, pureSlot]
  split
  · rw [one_smul]; exact small_step F hb hc _ _
  · simp [(Real.exp_pos _).le]

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel
