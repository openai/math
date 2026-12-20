module

public import OAI.NumberTheory.RankCircuits.Frames.Domain

/-!
# Quantitative thickness estimate using generic row blow-ups

Uniformly sample an integer row `r` with entries in `[N, 2N)`, expand that
linear form by relative factor `N`, and restore determinant by overall
contraction. Count short vectors in the image of any fixed lattice as
`N` tends to infinity. This elementary route avoids a Siegel integral.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix Filter

variable {n : Type*} [Fintype n] [DecidableEq n]


namespace Blow

def N (n : Type*) [Fintype n] (t : ℕ) : ℕ := (t+1)^Fintype.card n

omit [DecidableEq n] in
theorem N_pos (t : ℕ) : 0 < N n t := by unfold N; positivity

abbrev Sample (n : Type*) [Fintype n] (t : ℕ) := n → Fin (N n t)

instance {t : ℕ} : NeZero (N n t) := ⟨(N_pos t).ne'⟩

variable {t : ℕ}

def r (s : Sample n t) (j : n) : ℝ := N n t + ((s j).val : ℝ)

section
omit [DecidableEq n]
theorem N_ge (t : ℕ) : 1 ≤ (N n t : ℝ) := by exact_mod_cast N_pos t
theorem r_lower (s : Sample n t) (j) : (N n t : ℝ) ≤ r s j := by simp [r]
theorem r_pos (s : Sample n t) (j) : 0 < r s j :=
  lt_of_lt_of_le zero_lt_one ((N_ge _).trans (r_lower ..))
theorem r_upper (s : Sample n t) (j) : r s j ≤ 2 * (N n t : ℝ) := by
  rw [r,two_mul]
  exact add_le_add le_rfl (Nat.cast_le.mpr (s j).isLt.le)
end

def raw (i : n) (s : Sample n t) : Matrix n n ℝ :=
  (1 : Matrix ..).updateRow i (((N n t : ℝ) / r s i) • r s)

def mat (i : n) (s : Sample n t) :=
  ((t : ℝ)+1)⁻¹ • raw i s

theorem det (i : n) (s : Sample n t) : (mat i s).det = 1 := by
  have e (x : n → ℝ) : ((1 : Matrix ..).updateRow i x).det = x i := by
    have h := det_updateRow_sum 1 i x
    simpa [show (∑ k, x k • (1 : Matrix n n ℝ) k) = x from by
      ext; simp [Matrix.one_apply]] using h
  rw [mat, raw, det_smul, e, Pi.smul_apply, smul_eq_mul,
    div_mul_cancel₀ _ (r_pos s i).ne', inv_pow]
  unfold N
  push_cast
  exact inv_mul_cancel₀ (by positivity)

def A (i : n) (s : Sample n t) : GL n ℝ :=
  ((isUnit_iff_isUnit_det _).mpr (show IsUnit (mat i s).det from by rw [det]; simp)).unit

theorem abdet_A (i : n) (s : Sample n t) : abdet (A i s) = 1 := by
  change |(mat i s).det| = 1
  rw [det,abs_one]

private theorem raw_bounds {i : n} {s : Sample n t} {v : n → ℝ} {D : ℝ}
    (h : ‖raw i s *ᵥ v‖ ≤ D) :
    |r s ⬝ᵥ v| ≤ 2*D ∧ ‖v‖ ≤ (2 * Fintype.card n + 2) * D := by
  have D0 := (norm_nonneg _).trans h
  rw [pi_norm_le_iff_of_nonneg D0] at h
  simp only [mulVec,raw,Real.norm_eq_abs] at h
  have N0 := N_ge (n := n) t
  have off j (ne : j ≠ i) : |v j| ≤ D := by
    have a := h j
    rw [updateRow_ne ne] at a
    rwa [← one_mulVec v]
  have dot : |r s ⬝ᵥ v| ≤ 2*D := by
    have a := h i
    rw [updateRow_self, smul_dotProduct, smul_eq_mul, abs_mul,
      abs_of_pos (div_pos (by linarith) (r_pos ..)), div_mul_eq_mul_div,
      div_le_iff₀ (r_pos ..)] at a
    apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one N0)
    exact a.trans ((mul_le_mul_of_nonneg_left (r_upper ..) D0).trans_eq (by ring))

  refine ⟨dot, (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  intro j
  rw [Real.norm_eq_abs]
  by_cases ne : j ≠ i
  · exact (off _ ne).trans (le_mul_of_one_le_left D0
      (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]))
  obtain rfl : i = j := (not_ne_iff.mp ne).symm
  let S := Finset.univ.erase i
  have est : |∑ k ∈ S, r s k * v k| ≤ Fintype.card n * (2*r s i * D) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_card_nsmul _ _ (2*r s i * D) ?_).trans
    · rw [nsmul_eq_mul]
      gcongr
      · exact mul_nonneg (mul_nonneg (by norm_num) (r_pos ..).le) D0
      · exact Finset.card_le_univ _
    · intro k hk
      rw [abs_mul,abs_of_pos (r_pos ..)]
      exact mul_le_mul ((r_upper ..).trans (by gcongr; exact r_lower ..))
        (off _ (Finset.mem_erase.mp hk).1) (abs_nonneg _) (by have := r_pos s i; positivity)
  apply le_of_mul_le_mul_left _ (r_pos s i)
  rw [← abs_of_pos (r_pos s i), ← abs_mul, abs_of_pos (r_pos ..)]
  unfold dotProduct at dot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at dot
  apply abs_le.mpr
  have big := mul_le_mul_of_nonneg_right (N0.trans (r_lower s i)) D0
  rw [abs_le] at dot est
  unfold S at est
  constructor <;> linarith

variable [Nonempty n]

private theorem ticket {i : n} {s : Sample n t} {g : GL n ℝ} {δ : ℝ} (δ0 : 0 < δ)
    (bad : thick (A i s * g) < δ^2) :
    ∃ x : n → ℤ, ∃ d : ℤ, Prim x ∧ 0 < d ∧
      d • x ∈ ballPts g ((2*Fintype.card n+6)*δ*(t+1)) ∧
        let v := g.val *ᵥ zv x
        r s ⬝ᵥ v + 2*((t+1)*δ) ∈ Set.Ico (((d:ℝ)-1)*‖v‖) (d*‖v‖) := by
  unfold thick at bad
  obtain ⟨x,px,e⟩ := exists_prim_min (gram (A i s * g))
  let v := g.val *ᵥ zv x
  have v0 : 0 < ‖v‖ := by
    rw [norm_pos_iff]
    intro h
    apply px.ne_zero
    rw [← zv_eq_zero]
    exact mulVec_injective_iff_isUnit.mpr g.isUnit (by rw [mulVec_zero]; exact h)
  let T : ℝ := t+1
  have T0 : 0 < T := by unfold T; positivity
  let D := T*δ
  have b : ‖raw i s *ᵥ v‖ ≤ D := by
    rw [← e,eval_gram] at bad
    have h := (sup_sq_le_dot _).trans bad.le
    have a := le_of_sq_le_sq h δ0.le

    rw [Units.val_mul, ← mulVec_mulVec] at a
    change ‖(T⁻¹ • raw i s) *ᵥ v‖ ≤ _ at a
    rwa [smul_mulVec, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos T0,
      inv_mul_le_iff₀ T0] at a
  obtain ⟨dot,norm⟩ := raw_bounds b
  rw [abs_le] at dot
  let w := (r s ⬝ᵥ v + 2*D) / ‖v‖
  let d := ⌊w⌋+1
  have d0 : 0 < d :=
    add_pos_of_nonneg_of_pos (Int.floor_nonneg.mpr (div_nonneg (by linarith) v0.le)) zero_lt_one
  have dl : ((d:ℝ)-1)*‖v‖ ≤ r s ⬝ᵥ v + 2*D := by
    rw [← le_div_iff₀ v0]
    simpa [d,w] using Int.floor_le w
  refine ⟨x,d,px,d0,?_,dl,?_⟩
  · unfold ballPts
    rw [Set.mem_ofPred_eq,zv_zsmul,mulVec_smul,norm_smul,
      Real.norm_eq_abs,abs_of_pos (Int.cast_pos.mpr d0)]
    change (d:ℝ)*‖v‖ ≤ _ * T
    unfold D at *
    linarith
  · rw [← div_lt_iff₀ v0]
    unfold d; push_cast; exact Int.lt_floor_add_one w

omit [DecidableEq n] in
private theorem max_coord (v : n → ℝ) : ∃ j, |v j| = ‖v‖ := by
  obtain ⟨j,_,h⟩ := Finset.exists_max_image _ (fun i => ‖v i‖) Finset.univ_nonempty
  exact ⟨j, (norm_le_pi_norm v j).antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => h k (Finset.mem_univ k))⟩

omit [Nonempty n] in
private theorem recover {s s' : Sample n t} {j : n} {a b}
    (e : Function.update s j a = Function.update s' j b) (v : n → ℝ)
    (hj : |v j| = ‖v‖) (h : |r s ⬝ᵥ v - r s' ⬝ᵥ v| < ‖v‖) : s = s' ∧ a = b := by
  have off k (ne : k ≠ j) : s k = s' k := by simpa [ne] using congrFun e k
  rw [← sub_dotProduct] at h
  unfold dotProduct at h
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
      intro k _ ne
      simp [r,off k ne]),
    abs_mul,hj, Pi.sub_apply] at h
  refine ⟨?_, by simpa using congrFun e j⟩
  funext k
  by_cases ne : k ≠ j
  · exact off k ne
  rw [not_ne_iff] at ne
  subst k
  have close : |r s j - r s' j| < 1 := by
    by_contra! ge
    exact h.not_ge (le_mul_of_one_le_left (norm_nonneg _) ge)
  simp only [r, add_sub_add_left_eq_sub, abs_lt, sub_lt_iff_lt_add] at close
  rw [lt_sub_iff_add_lt, neg_add_eq_sub, sub_lt_iff_lt_add] at close
  norm_cast at close
  exact Fin.ext (by omega)

def Bad (g : GL n ℝ) (δ : ℝ) (i : n) (t : ℕ) : Set (Sample n t) :=
  {s | thick (A i s * g) < δ^2}

theorem counting (g : GL n ℝ) {δ : ℝ} (δ0 : 0 < δ) (i : n) (t : ℕ) :
    Nat.card (Bad g δ i t) * N n t ≤
      Nat.card (Sample n t) * Nat.card (ballPts g ((2*Fintype.card n+6)*δ*(t+1))) := by
  let P := ballPts g ((2*Fintype.card n+6)*δ*(t+1))
  have : Finite P := finite_ballPts ..
  choose x d p d0 mem key using fun s : Bad g δ i t => ticket δ0 s.property
  choose j mj using max_coord (n := n)
  let v s := g.val *ᵥ zv (x s)
  let f : Bad g δ i t × Fin (N n t) → Sample n t × P
    | (s,a) => (Function.update s.val (j (v s)) a, ⟨_, mem s⟩)
  have inj : Function.Injective f := by
    rintro ⟨s,a⟩ ⟨s',a'⟩ e
    have eq : Function.update s.val (j (v s)) a = Function.update s'.val (j (v s')) a' :=
      congrArg Prod.fst e
    obtain ⟨ed,ex⟩ := prim_smul_unique (p s) (p s') (d0 s) (d0 s')
      (congrArg Subtype.val (congrArg Prod.snd e))
    rw [show v s = v s' by unfold v; rw [ex]] at eq
    have close : |r s.val ⬝ᵥ v s' - r s'.val ⬝ᵥ v s'| < ‖v s'‖ := by
      have h := key s
      rw [ed,ex] at h
      obtain ⟨l,u⟩ := h
      obtain ⟨l',u'⟩ := key s'
      unfold v
      rw [abs_lt]
      constructor <;> linarith
    obtain ⟨es,ea⟩ := recover eq _ (mj _) close
    exact Prod.ext (Subtype.ext es) ea
  simpa [Nat.card_prod, P] using Nat.card_le_card_of_injective f inj

end Blow

def threshold (d : ℕ) : ℝ := (2048 * (2*d+6 : ℝ))⁻¹

theorem threshold_pos (d) : 0 < threshold d := by unfold threshold; positivity

def error (d : ℕ) : ℝ := (1/256 : ℝ)^d

theorem error_pos (d) : 0 < error d := by unfold error; positivity

theorem error_le {d} (hd : 0 < d) : error d ≤ 1/256 :=
  pow_le_of_le_one (by norm_num) (by norm_num) hd.ne'

namespace Blow
variable [Nonempty n]

theorem rarely {g : GL n ℝ} (hg : g ∈ band) (i : n) :
    ∀ᶠ t in atTop,
      (Nat.card (Bad g (threshold (Fintype.card n)) i t) : ℝ) ≤
        Fintype.card (Sample n t) * error (Fintype.card n) := by
  let d := Fintype.card n
  let C := (2*d+6 : ℝ)
  let δ := threshold d
  have δ0 : 0 < δ := threshold_pos d
  have C0 : 0 < C := by unfold C; positivity
  have lim : Tendsto (fun t : ℕ => C*δ*(t+1 : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos C0 δ0) (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  filter_upwards [lim.eventually (card_ballPts g)] with t ht
  let R := C*δ*(t+1 : ℝ)
  have eq : 4*R = ((1/2)*(1/256)) * (t+1 : ℝ) := by
    change 4*(C*(2048*C)⁻¹*_) = _
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr (N_pos (n := n) t))
  rw [← @Nat.card_eq_fintype_card (Sample n t), mul_assoc]
  have bound : (Nat.card (ballPts g R) : ℝ) ≤ error d * N n t := by
    apply ht.trans
    change (4*R)^_ / abdet g ≤ _
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hg.1), eq, mul_pow, mul_pow, mul_assoc]
    unfold N
    push_cast
    rw [mul_comm (error d * _)]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_of_le_one (by norm_num) (by norm_num) Fintype.card_pos.ne').trans hg.1)
      (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  exact counting g δ0 i t

end Blow
end OAI.NumberTheory.RankCircuits.Frames
