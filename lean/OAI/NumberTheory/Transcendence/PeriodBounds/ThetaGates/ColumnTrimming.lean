module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LeadingCoefficients
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CuspLipschitz

/-!
# Orders of the theta blocks, extension after column trimming

Descend the entries with the column-minimum order removed.
Invertibility at zero follows because the formal order and leading
coefficient of the determinant are genuine (`Iridescence`).
-/

@[expose] public section
noncomputable section

open Metric Filter Set UpperHalfPlane
open scoped Matrix Topology

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open Function.Periodic PadicLogarithms.Torus
open scoped Matrix.Norms.Elementwise

/-! ## Elementary estimates -/

lemma cuspD_small {x : ℝ} (hx : |x| ≤ 1/2) : integerDistance x = |x| := by
  rcases (abs_le.mp hx).2.eq_or_lt with rfl|lt
  · simpa using cuspD_fract 0
  · rw [cuspD_abs, round_eq_zero_iff.mpr ⟨(abs_le.mp hx).1,lt⟩, Int.cast_zero, sub_zero]

lemma cuspD_center (x : ℝ) (n : ℤ) (h : |x-n| ≤ 1/2) :
    integerDistance x ^ 2 = (x-n)^2 := by
  have e := cuspD_add_int (x-n) n
  rw [sub_add_cancel,cuspD_small h] at e
  rw [e,sq_abs]

lemma cuspD_parallelogram (u v : ℝ) (h : integerDistance u + integerDistance v ≤ 1/2) :
    integerDistance u ^ 2 + integerDistance v ^ 2 = (integerDistance (u+v)^2 + integerDistance (u-v)^2)/2 := by
  rw [cuspD_abs,cuspD_abs] at h ⊢
  rw [sq_abs,sq_abs,cuspD_center (u+v) (round u + round v),
    cuspD_center (u-v) (round u - round v), Int.cast_add, Int.cast_sub]
  · ring
  · rw [Int.cast_sub, sub_sub_sub_comm]
    exact (abs_sub ..).trans h
  · rw [Int.cast_add, add_sub_add_comm]
    exact (abs_add_le ..).trans h

lemma cuspD_lip (x y) (n : ℤ) :
    |integerDistance x ^ 2 - integerDistance y ^ 2| ≤ |x-(y+n)| := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (cuspD_nonneg _) (cuspD_nonneg _))]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _)
    (by linarith [cuspD_bound x,cuspD_bound y])) ?_
  rw [← cuspD_add_int y n]
  have h : LipschitzWith 1 integerDistance := lipschitz_infDist_pt _
  simpa [Real.dist_eq] using h.dist_le_mul x (y+n)

lemma cuspD_sq_bound (x) : integerDistance x ^ 2 ≤ 1/4 :=
  (pow_le_pow_left₀ (cuspD_nonneg x) (cuspD_bound x) 2).trans (by norm_num)

theorem cuspCompatibility_holds : CuspCompatibility := by
  intro l k b c w u f g p q j hp hq e v
  rw [Level.order,Level.order,ite_eq_right hp,ite_eq_right hq,e,two_mul]
  dsimp only
  rw [add_sub_add_right_eq_sub, sub_sub_sub_comm]
  refine (abs_sub ..).trans (add_le_add ((abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)) ?_)
  all_goals
    refine (cuspD_lip _ _ (v true)).trans (le_trans ?_ (dist_le_pi_dist _ _ true))
    rw [Real.dist_eq,Pi.add_apply,inc]
    exact le_of_eq (congrArg abs (by ring))

namespace Level

variable (l : Level)

lemma order_bound (b w f p j) : |l.order b w f p j| ≤ 1 := by
  rw [order]
  split
  · norm_num
  refine abs_le.mpr ⟨?_,?_⟩
  · exact le_trans (by norm_num)
      (add_le_add_left (sub_le_sub (le_min (sq_nonneg _) (sq_nonneg _)) (cuspD_sq_bound _)) _)
  · exact le_trans (add_le_add_left (sub_le_sub
      ((min_le_left ..).trans (cuspD_sq_bound _)) (sq_nonneg _)) _) (by norm_num)

lemma order_lip (b w f g p j) (v : Plane ℤ) :
    |l.order b w f p j - l.order b w g p j| ≤ 2 * dist (l.coord b f) (l.coord b g + inc v) := by
  by_cases h : p = 0
  · rw [order,order,ite_eq_left h,ite_eq_left h,sub_self,abs_zero]; positivity
  exact cuspCompatibility_holds l l b b w w f g p p j h h rfl v

variable (b : Frame) (w : l.Half) (f : l.F) {p : l.A}

lemma theta_double (τ) (hp : p ≠ 0) :
    theta τ (2 * Z τ (l.coord b f)) ≠ 0 ∧
    theta τ (2 * Z τ (w.val p)) ≠ 0 := by
  simp only [← Z_double, theta_ne_iff]
  exact ⟨l.double_not_mem b f,l.half_miss w hp⟩

lemma block_det_ne (τ p) : (l.block w τ (l.coord b f) p).det ≠ 0 := by
  rw [block]
  split
  · simp
  next hp =>
    rw [raw_det]
    exact div_ne_zero (mul_ne_zero ((odd_ne_iff ..).mpr (l.double_not_mem b f))
      ((odd_ne_iff ..).mpr (l.half_miss w hp))) (pow_ne_zero _ (l.odd_grid b f τ))

lemma block_unit (τ p) : IsUnit (l.block w τ (l.coord b f) p) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (l.block_det_ne b w f τ p))

lemma block_diff (p σ j) (τ : ℍ) :
    DifferentiableAt ℂ (fun z => l.block w (ofComplex z) (l.coord b f) p σ j) τ := by
  unfold block
  split
  · exact differentiableAt_const _
  · exact (analytic_raw (analytic_coe_ofComplex τ) (l.coord_not_mem b f) _ σ j).differentiableAt

lemma den_pos : 0 < l.den := by
  have := NeZero.pos l.N
  have := NeZero.pos l.M
  unfold den
  positivity

/-! ## Descent -/

lemma clear_order (p j) : Clear l.den (l.order b w f p j) := by
  by_cases hp : p = 0
  · rw [order,ite_eq_left hp]
    exact .zero
  have col := l.columns b w f hp
  let v := l.coord b f
  have h σ k := ((even_good ..).clear (col.clear.2.2.2 σ k)).sub
    (clear_twice ((odd_good v).clear col.clear.1))
  obtain ⟨-, i, a, c⟩ := col.opposite
  dsimp only at a c
  rcases show j = i ∨ j = !i by cases j <;> cases i <;> simp with eq | eq
  · subst j; exact a ▸ h _ _
  · subst j; exact c ▸ h _ _

lemma order_rat (p j) : ∃ k : ℤ, l.order b w f p j * l.den = k := by
  rw [mul_comm]
  exact (l.clear_order b w f _ _).mem_bot

lemma entry_cusp {d} (hd : 0 < d) (hden : l.den ∣ d) (hp : p ≠ 0) (σ j) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 1) ∧
      ∀ τ : ℍ, u (qParam d τ) =
        l.block w τ (l.coord b f) p σ j * e (-(τ:ℂ)*l.order b w f p j) := by
  have col := l.columns b w f hp
  let v := l.coord b f
  obtain ⟨c, hc⟩ : ∃ c, InitialAt (fun τ => l.block w τ v p σ j) (l.order b w f p j) c := by
    simp only [block, ite_eq_right hp]
    exact (((even_good ..).lead.const_mul _).div (odd_good v).lead.sq
      (pow_ne_zero _ col.determinant.2.2.2.2.2.2.1)).mono (col.opposite.1 σ j)
  have per (τ u : ℍ) (eq : (u:ℂ) = τ+d) :
      l.block w u v p σ j = l.block w τ v p σ j := by
    simp only [block, ite_eq_right hp, raw, Matrix.of_apply]
    rw [(even_good ..).period (col.clear.2.2.2 σ j) hden eq,
      (odd_good v).period col.clear.1 hden eq]
  obtain ⟨u,hu,eq⟩ := hc.descend (l.block_diff b w f p σ j) hd
    ((l.clear_order b w f p j).mono hden) per
  exact ⟨u,hu,fun τ => by rw [eq, trim, neg_mul, mul_comm _ (τ:ℂ), ← neg_mul]⟩

lemma cusp (p) (d : ℕ) (hd : 0 < d) (hden : l.den ∣ d) :
    ∃ u : ℂ → Mat Bool, DifferentiableOn ℂ u (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, IsUnit (u z)) ∧
      ∀ τ : ℍ, u (qParam d τ) =
        l.block w τ (l.coord b f) p *
        Matrix.diagonal (fun j => e (-(τ:ℂ) * l.order b w f p j)) := by
  by_cases hp : p = 0
  · exact ⟨fun _ => 1,differentiableOn_const _,fun _ _ => isUnit_one,fun τ => by
      simp [block,order,hp,e_zero]⟩
  choose v hv eq using l.entry_cusp b w f hd hden hp
  let u (z) : Mat Bool := Matrix.of fun σ j => v σ j z
  have hu : DifferentiableOn ℂ u (ball 0 1) :=
    differentiableOn_pi.mpr fun _ => differentiableOn_pi.mpr (hv _)
  have eq' (τ : ℍ) : u (qParam d τ) =
      l.block w τ (l.coord b f) p *
        Matrix.diagonal (fun j => e (-(τ:ℂ) * l.order b w f p j)) := by
    ext : 1
    rw [Matrix.mul_diagonal]
    exact eq _ _ _
  have det (τ : ℍ) : (u (qParam d τ)).det =
      trim (fun s => (l.block w s (l.coord b f) p).det)
        (l.order b w f p false + l.order b w f p true) τ := by
    rw [eq',Matrix.det_mul,Matrix.det_diagonal,Fintype.prod_bool,← e_add,trim,
      Complex.ofReal_add]
    ring_nf
  refine ⟨u,hu,fun z hz => (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_),eq'⟩
  by_cases h : z = 0
  · subst z
    obtain ⟨_, _, _, _, a, c, ne, lead⟩ := (l.columns b w f hp).determinant
    refine (lead.origin hd
      (continuous_id.matrix_det.continuousAt.comp (hu.continuousOn.continuousAt
        (isOpen_ball.mem_nhds hz))) det).trans_ne ?_
    exact div_ne_zero (mul_ne_zero a c) (pow_ne_zero _ ne)
  · have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
    let τ : ℍ := ⟨invQParam d z, im_invQParam_pos_of_norm_lt_one pos (by simpa using hz) h⟩
    rw [← show qParam d τ = z from qParam_right_inv pos.ne' h,det,trim]
    exact mul_ne_zero (l.block_det_ne b w f τ p) (e_ne _)

lemma coord_dist (g) : dist (l.coord b f) (l.coord b g) = ‖digit f - digit g‖ / l.M := by
  rw [dist_eq_norm, coord_mesh]
  apply (eq_div_iff (NeZero.ne (l.M:ℝ))).mpr
  rw [mul_comm, ← Real.norm_natCast l.M, ← norm_smul, unitShift.sub]

/-- Rates, possibly after changing charts. -/
lemma orders (U : Mat l.Wire) (hU : U ∈ unitary (Mat l.Wire)) (q : Equiv.Perm l.F) :
    ∃ s : l.Rates, s.U = U ∧ s.e = q ∧
      ∀ f p j, s.r (q f) (p,j) = 2 * Real.pi * l.order b w f p j := by
  have π0 : 0 ≤ 2 * Real.pi := by positivity
  have π1 : 2 * Real.pi ≤ 50 := by linarith [Real.pi_le_four]
  refine ⟨⟨fun f i => 2 * Real.pi * l.order b w (q.symm f) i.1 i.2,
    U,hU,?_,q,?_⟩,rfl,rfl,fun _ _ _ => by simp⟩
  · intro f i
    rw [abs_mul,abs_of_nonneg π0]
    exact (mul_le_mul π1 (l.order_bound ..) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · intro f g i
    rw [q.symm_apply_apply,q.symm_apply_apply, ← mul_sub, abs_mul, abs_of_nonneg π0,
      ← coord_dist l b f g]
    refine (mul_le_mul π1 (l.order_lip _ _ _ _ _ _ 0) (abs_nonneg _) (by norm_num)).trans ?_
    rw [inc_zero, add_zero, ← mul_assoc]
    norm_num

end Level
end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
