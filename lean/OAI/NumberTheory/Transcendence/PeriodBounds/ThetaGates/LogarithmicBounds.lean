module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MatrixIdentities
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Intertwining
import OAI.Analysis.TensorNorm
import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.Norm
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SingularDrift

/-!
# Logarithmic estimates, closing the gate

Singular-value bounds on blocks from determinant (and largest
singular value from entry bounds). We work with receipts (raw
SVD witnesses); reuse Schanuel and GateCosts singular-value
results (cf. `GateCosts.Tab` for the normalized RMS implications).
Combine into the theta gate.
-/

@[expose] public section
noncomputable section

open Set
open scoped Matrix MatrixGroups UpperHalfPlane BigOperators

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

section Receipt

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
variable {A : Mat I} {r : I → ℝ}

open OAI.NumberTheory.Transcendence.Schanuel Spectrum

private lemma receipt_iff : Receipt A r ↔ ∃ s : LogSVD A, s.pitch = r := by
  constructor
  · rintro ⟨u,hu,v,hv,h⟩
    exact ⟨⟨_,u,v,hu.2,hv.2,h⟩, rfl⟩
  · rintro ⟨s,rfl⟩
    exact ⟨_, ⟨s.mul_left,s.left_mul⟩, _, ⟨s.mul_right,s.right_mul⟩, s.eq_mul⟩

lemma exists_receipt (h : IsUnit A) : ∃ r, Receipt A r :=
  ⟨_, receipt_iff.mpr ⟨Schanuel.ComplexGL.stave h.unit,rfl⟩⟩

lemma Receipt.unique {s} (h : Receipt A r) (k : Receipt A s) :
    ∃ e : Equiv.Perm I, ∀ i, r i = s (e i) := by
  obtain ⟨a,rfl⟩ := receipt_iff.mp h
  obtain ⟨b,rfl⟩ := receipt_iff.mp k
  exact GateCosts.pitches a b

lemma receipt_unitary (h : A ∈ unitary (Mat I)) : Receipt A 0 :=
  receipt_iff.mpr ⟨LogSVD.iso A h.2,rfl⟩

lemma Receipt.left {U} (h : Receipt A r) (hU : U ∈ unitary (Mat I)) : Receipt (U * A) r := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  exact ⟨_, mul_mem hU hu, _, hv, by simp [mul_assoc]⟩

lemma Receipt.right {V} (h : Receipt A r) (hV : V ∈ unitary (Mat I)) : Receipt (A * V) r := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  exact ⟨_, hu, _, mul_mem hv hV, mul_assoc ..⟩

-- as in GateCosts.sd_pitch_blocks
lemma receipt_ctrl {a : I → Mat J} {s : I → J → ℝ} (h : ∀ i, Receipt (a i) (s i)) :
    Receipt (ctrl a) (fun ij => s ij.1 ij.2) := by
  choose u hu h using h
  choose v hv h using h
  refine ⟨_,ctrl_unitary hu, _, ctrl_unitary hv, ?_⟩
  rw [ctrl_diagonal,ctrl_mul,ctrl_mul]
  exact congrArg ctrl (funext h)

lemma bill_ctrl {a : I → Mat J} {c} (h : Tab a c) : Bill (ctrl a) c := by
  obtain ⟨d,h,le⟩ := h
  choose s hs h using h
  refine ⟨_,receipt_ctrl hs, le_trans ?_ le⟩
  rw [← Finset.univ_product_univ, Finset.expect_product]
  exact Finset.expect_le_expect fun i _ => h i

lemma Receipt.bound {a : Mat Bool} {r} (h : Receipt a r)
    {u v} (hu : ∀ i j, ‖a i j‖ ≤ Real.exp u)
    (hv : -v ≤ Real.log ‖a.det‖) (hv0 : 0 ≤ v) (i) :
    |r i| ≤ u + Real.log 4 + v := by
  obtain ⟨s,rfl⟩ := receipt_iff.mp h
  have hi : ∀ j, s.pitch j ≤ u + Real.log 4 := by
    apply s.norm_le_exp.mp
    rw [Real.exp_add,Real.exp_log (by norm_num)]
    apply (a.l2_opNorm_le_sum_norm).trans
    simp only [Fintype.sum_bool]
    linarith [hu true true,hu true false,hu false true,hu false false]
  rw [abs_le]
  rw [s.log_det,Fintype.sum_bool] at hv
  cases i <;> constructor <;> linarith [hi true,hi false]

end Receipt

open Real

structure Chop (τ : ℍ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  lower (v) : exp (-C) * gap v ≤ ‖oddNorm τ v‖
  upper (v) : ‖oddNorm τ v‖ ≤ exp C
  even (v j) : ‖evenNorm τ v j‖ ≤ exp C

lemma chop {K : Set ℍ} (hK : IsCompact K) : ∃ C, 0 ≤ C ∧ ∀ τ ∈ K, Chop τ C := by
  obtain ⟨c,hc,h⟩ := distortion K hK
  refine ⟨log c, log_nonneg hc, fun τ hτ => ⟨log_nonneg hc, ?_, ?_, ?_⟩⟩
  · simpa [exp_neg,exp_log (by linarith : 0 < c)] using fun v => (h τ hτ v).1
  · rw [exp_log (by linarith : 0 < c)]
    exact fun v => (h τ hτ v).2.1.trans (mul_le_of_le_one_right (by linarith)
      ((gap_le_half _).trans (by norm_num)))
  · rw [exp_log (by linarith : 0 < c)]
    exact fun v => (h τ hτ v).2.2

namespace Chop

variable {τ : ℍ} {C x y : ℝ} {v w : Plane ℝ}

lemma pole (h : Chop τ C) (hv : exp (-x) ≤ gap v) :
    exp (-(C + x)) ≤ ‖oddNorm τ v‖ := by
  apply le_trans _ (h.lower v)
  rw [neg_add,exp_add]
  gcongr

lemma odd (h : Chop τ C) (hv : exp (-x) ≤ gap v) (hx : 0 ≤ x) :
    |log ‖oddNorm τ v‖| ≤ C + x := by
  have hp := (exp_pos _).trans_le (h.pole hv)
  exact abs_le.mpr ⟨(le_log_iff_exp_le hp).mpr (h.pole hv),
    ((log_le_iff_le_exp hp).mpr (h.upper v)).trans (by linarith)⟩

lemma through (v) :
    gap ((2:ℝ) • v) / 2 ≤ gap v ∧ gap ((2:ℝ) • v) / 2 ≤ gap ((2:ℝ) • v) := by
  constructor
  · obtain ⟨u,hu⟩ := gap_attains v
    rw [hu]
    apply (gap_scaled v _ (by norm_num : (0:ℝ) < 2)).2
    refine ⟨(2:ℕ) • u, ?_⟩
    dsimp only
    rw [inc_nsmul,smul_smul]
    norm_num
  · exact half_le_self (gap_nonneg _)

lemma entries (h : Chop τ C) (hv : exp (-x) ≤ gap v) (w i j) :
    ‖raw τ v w i j‖ ≤ exp (C + (C+x)*2) := by
  rw [raw,Matrix.of_apply,norm_div,norm_mul,norm_e_real,norm_pow,one_mul,
    show C + (C+x)*2 = C - ↑(2:ℕ) * (-(C+x)) by push_cast; ring,exp_sub,exp_nat_mul]
  gcongr
  · exact h.even ..
  · exact h.pole hv

lemma bound (h : Chop τ C) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hv : exp (-x) ≤ gap ((2:ℝ) • v) / 2) (hw : exp (-y) ≤ gap ((2:ℝ) • w)) :
    IsUnit (raw τ v w) ∧
    ∀ r, Receipt (raw τ v w) r → ∀ j, |r j| ≤ 9*C + log 4 + 4*x + y := by
  have hv' := hv.trans (through v).1
  have hp := (exp_pos _).trans_le (h.pole hv')
  have d : exp (-(6*C + x + y)) ≤ ‖(raw τ v w).det‖ := by
    rw [raw_det,norm_div,norm_mul,norm_pow,
      show -(6*C + x + y) = -(C+x) + -(C+y) - (↑(4:ℕ)*C) by push_cast;ring,
      exp_sub,exp_add,exp_nat_mul]
    gcongr
    · exact h.pole (hv.trans (through v).2)
    · exact h.pole hw
    · exact h.upper _
  have p := (exp_pos _).trans_le d
  rw [Matrix.isUnit_iff_isUnit_det]
  refine ⟨(norm_pos_iff.mp p).isUnit, fun _ hr j => ?_⟩
  exact (hr.bound (h.entries hv' w) ((le_log_iff_exp_le p).mpr d)
    (by have := h.nonneg; positivity) j).trans (by linarith)

end Chop

lemma exp_neg_abs_log {x : ℝ} (hx : 0 < x) : exp (-|log x|) ≤ x :=
  (le_log_iff_exp_le hx).mp (neg_abs_le _)

namespace Level

variable (l : Level)

def wet (b : Frame) (f : l.F) : ℝ := |log (gap ((2:ℝ) • l.coord b f) / 2)|

def cold (p : l.A) : ℝ := |log (gap (frac p))|

lemma wet_le (b f) : exp (-l.wet b f) ≤ gap ((2:ℝ) • l.coord b f) / 2 :=
  exp_neg_abs_log (half_pos (lt_of_lt_of_le (by have := pitch_pos l.M; positivity) (l.coord_gap b f)))

lemma cold_le (w : l.Half) {p} (hp : p ≠ 0) :
    exp (-l.cold p) ≤ gap ((2:ℝ) • w.val p) := by
  rw [l.half_gap w hp]
  exact exp_neg_abs_log (lt_of_lt_of_le (by have := pitch_pos l.N; positivity) (freq_gap hp))

lemma toll_eq (C b f p) : l.toll C b f p = C + 4*l.wet b f + l.cold p := rfl

lemma toll_nonneg {C} (hC : 0 ≤ C) (b f p) : 0 ≤ l.toll C b f p := by
  unfold toll
  positivity

lemma block_bound {τ C} (h : Chop τ C) (b w f p) :
    let v := l.coord b f
    let B := l.toll (9*C + log 4) b f p
    |log ‖oddNorm τ v‖| ≤ B ∧ |log ‖oddNorm τ ((2:ℝ) • v)‖| ≤ B ∧
    (p ≠ 0 → |log ‖oddNorm τ ((2:ℝ) • (w : l.Half).val p)‖| ≤ B) ∧
    ∀ r, Receipt (l.block w τ v p) r → ∀ j, |r j| ≤ B := by
  dsimp only
  have we := l.wet_le b f
  have xp : 0 ≤ l.wet b f := abs_nonneg _
  have yp : 0 ≤ l.cold p := abs_nonneg _
  have := h.nonneg
  have := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  rw [toll_eq]
  refine ⟨(h.odd (we.trans (Chop.through _).1) xp).trans (by linarith),
    (h.odd (we.trans (Chop.through _).2) xp).trans (by linarith),
    fun hp => (h.odd (l.cold_le w hp) yp).trans (by linarith), ?_⟩
  rw [block]
  split
  · intro r hr j
    obtain ⟨e,he⟩ := hr.unique (receipt_unitary (one_mem _))
    rw [he,Pi.zero_apply,abs_zero]
    positivity
  next hp => exact (h.bound xp yp we (l.cold_le w hp)).2

end Level

namespace Level

open Flakes

def sea (n : ℕ) : ℝ := max 1 (WeightedMesh.bound n)

lemma sea_pos (n) : 0 < sea n := zero_lt_one.trans_le (le_max_left ..)

variable (l : Level)

lemma wet_moment (b n) : (𝔼 f, l.wet b f ^ n) ≤ sea n :=
  ((regular l b).moments n).trans (le_max_right ..)

lemma cold_moment_pos (n) : (𝔼 p : {p : l.A // p ≠ 0}, l.cold p.val ^ n) ≤ sea n :=
  ((frequencies l.N).moments n).trans (le_max_right ..)

lemma cold_moment (n) : (𝔼 p, l.cold p ^ n) ≤ sea n := by
  rcases eq_or_ne n 0 with rfl|hne
  · simp [sea]
  have z : gap (frac (0 : l.A)) = 0 := by
    rw [frac_zero,gap]
    exact Metric.infDist_zero_of_mem ⟨_,inc_zero⟩
  calc
    _ ≤ 𝔼 p : {p : l.A // p ≠ 0}, l.cold p.val ^ n := by
      simp only [Finset.expect_eq_sum_div_card,Finset.card_univ]
      rw [← Fintype.sum_subtype_add_sum_subtype (· = 0),
        Finset.sum_eq_zero (fun i _ => by rw [i.property,cold,z,log_zero,abs_zero,zero_pow hne]),
        zero_add]
      cases isEmpty_or_nonempty {p : l.A // p ≠ 0}
      · simp
      · have hp (p) : 0 ≤ l.cold p := abs_nonneg _
        gcongr
        · exact Finset.sum_nonneg fun _ _ => pow_nonneg (hp _) _
        exact Fintype.card_subtype_le _
    _ ≤ _ := l.cold_moment_pos n

def bank (C : ℝ) (n : ℕ) : ℝ :=
  2^(n-1) * (2^(n-1) * (C^n + 4^n * sea n) + sea n)

lemma toll_joint {J : Type} [Fintype J] {C} (hC : 0 ≤ C) (b n)
    {p : J → l.A} (hp : (𝔼 j, l.cold (p j) ^ n) ≤ sea n) :
    (𝔼 f, 𝔼 j, l.toll C b f (p j) ^ n) ≤ bank C n := by
  cases isEmpty_or_nonempty J
  · simp
    unfold bank
    have := sea_pos n
    positivity
  calc
    _ ≤ 𝔼 f, 𝔼 j, 2^(n-1) *
        (2^(n-1) * (C^n + 4^n * l.wet b f ^ n) + l.cold (p j)^n) := by
      refine Finset.expect_le_expect fun f _ => Finset.expect_le_expect fun j _ => ?_
      have w : 0 ≤ l.wet b f := abs_nonneg _
      rw [toll_eq,← mul_pow]
      refine (add_pow_le (by positivity) (abs_nonneg _) n).trans ?_
      gcongr
      exact add_pow_le hC (by positivity) n
    _ ≤ _ := by
      simp only [← Finset.mul_expect, Finset.expect_add_distrib, Fintype.expect_const,bank]
      gcongr
      exact l.wet_moment b n

lemma toll_moment {C} (hC : 0 ≤ C) (b n) :
    (𝔼 f, 𝔼 p, l.toll C b f p ^ n) ≤ bank C n :=
  l.toll_joint hC b n (p := id) (l.cold_moment n)

lemma moments {C} (hC : 0 ≤ C) (n b) (r : l.F → l.A → ℝ)
    (hr : ∀ f p, |r f p| ≤ l.toll C b f p) :
    (𝔼 f, 𝔼 p, |r f p| ^ n) ≤ bank C n ∧
    (𝔼 f, 𝔼 p : {p : l.A // p ≠ 0}, |r f p.val| ^ n) ≤ bank C n := by
  refine ⟨le_trans ?_ (l.toll_moment hC b n),
    le_trans ?_ (l.toll_joint hC b n (l.cold_moment_pos n))⟩ <;>
    exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
      pow_le_pow_left₀ (abs_nonneg _) (hr ..) _

lemma logs {τ C} (h : Chop τ C) (n b w) :
    ∃ r : l.F → l.A → Bool → ℝ, (∀ f p, Receipt (l.block w τ (l.coord b f) p) (r f p)) ∧
      (𝔼 f, 𝔼 p, 𝔼 j, |r f p j| ^ n) ≤ bank (9*C + log 4) n := by
  choose r hr using fun f p => exists_receipt (l.block_unit b w f τ p)
  have := h.nonneg
  refine ⟨r,hr,le_trans ?_ (l.toll_moment (by positivity) b n)⟩
  refine Finset.expect_le_expect fun f _ => Finset.expect_le_expect fun p _ =>
    Finset.expect_le Finset.univ_nonempty fun j _ => ?_
  gcongr
  exact (l.block_bound h b w f p).2.2.2 _ (hr f p) _

lemma tab {τ C} (h : Chop τ C) (γ : SL(2,ℤ)) (b' w) :
    Tab (l.gate b' w (γ • τ)) (max 1 (bank (9*C + log 4) 2)) := by
  obtain ⟨b,hb⟩ := (refract γ).surjective b'
  obtain ⟨T⟩ := l.turn γ w hb
  obtain ⟨r,hr,m⟩ := l.logs h 2 b w
  let d (f) := 𝔼 p, 𝔼 j, (r f p j)^2
  refine ⟨d ∘ T.e.symm, ?_, le_trans ?_ (le_max_right ..)⟩
  · rintro g
    obtain ⟨f,rfl⟩ := T.e.surjective g
    rw [Function.comp_apply,Equiv.symm_apply_apply,
      ← show
        perm (T.d f) * l.gate b w τ f * star T.U =
          l.gate b' w (γ • τ) (T.e f) by rw [← T.face_eq,mul_assoc,T.unitaryU.2,mul_one]]
    have rg : Receipt (l.gate b w τ f) _ := (receipt_ctrl (hr f)).left l.wave_unitary
    refine ⟨_, (rg.left (perm_unitary _)).right (Unitary.star_mem T.unitaryU), ?_⟩
    rw [← Finset.univ_product_univ, Finset.expect_product]
  · rw [Fintype.expect_equiv T.e.symm (d ∘ T.e.symm) d (fun _ => rfl)]
    simpa only [d,sq_abs] using m

end Level

theorem gates_holds : Gates where
  den_pos := Level.den_pos
  wave := Level.wave_unitary
  frequency := Level.wave_translate
  signed := Level.signed
  shift := Level.shift_block
  change_half l w w' p := by
    obtain ⟨u,⟨a,b,c⟩,h⟩ := l.change_half w w' p
    exact ⟨u,a,b,c,h⟩
  binary_rule := binary_rule
  chirp_rule := chirp_rule
  pauli_finite := pauli_finite
  pauli_group :=
    ⟨pauli_one, fun _ h => ⟨pauli_unitary h, pauli_star h, fun _ => pauli_mul h⟩⟩
  pauli_comm := pauli_comm
  turns_group _ := ⟨turns_one, fun _ h => ⟨turns_star h, fun _ => turns_mul h⟩⟩
  turns_basic := Level.basic_turns
  turns_finite := turns_finite
  odd_grid := Level.odd_grid
  theta_double l b f τ w := l.theta_double b w f τ
  unit := Level.gate_unit
  holo := Level.gate_diff
  unit_total := Level.total_unit
  holo_total := Level.total_diff
  turn l _ _ w γ := l.turn γ w
  input_one := Level.input_one
  input_mul := Level.input_mul
  finite := Level.finite_input
  dark := Level.dark
  const_dark := Level.const_dark

  compact K hK := by
    obtain ⟨_,_,h⟩ := chop hK
    exact ⟨_, le_max_left .., fun τ hτ γ l b w =>
      let t := l.tab (h τ hτ) γ b w; ⟨t,bill_ctrl t⟩⟩
  logs K hK n := by
    obtain ⟨_,_,h⟩ := chop hK
    exact ⟨_, fun τ hτ l => l.logs (h τ hτ) n⟩
  order_rat := Level.order_rat
  order_bound := Level.order_bound
  order_lip := Level.order_lip
  cusp := Level.cusp
  order_rates l b w := l.orders b w 1 (one_mem _) 1
  tail := Level.tail

theorem thetaGate_holds (g : Grids) (j : Jacobi) (m : Gates) : ThetaGate :=
  ⟨g,j,m⟩

theorem thetaMatrixLaws_holds (h : ThetaGate) : ThetaMatrixLaws where
  gate := h
  unique := Receipt.unique
  pointwise hK := by
    obtain ⟨_,hc,h'⟩ := chop hK
    exact ⟨_, by positivity, fun τ hτ l => l.block_bound (h' τ hτ)⟩
  moments _ hc n := ⟨_, fun l => l.moments hc n⟩
  signed l p σ := by
    cases σ
    · exact ⟨0,by simp [sign,inc_zero]⟩
    · have neg (R : Type) [CommRing R] (v) : LPerm R (-1) v = -v := by
        have e : LZ R (-1) = -1 := by
          ext i j
          simp [LZ,motion_apply,reverseSign_apply,Matrix.one_apply]
          intro hn; simp [hn]
        rw [LPerm_apply,e]
        rw [Matrix.neg_mulVec,Matrix.one_mulVec]
      simpa [neg,sign] using move_frac (-1) p
  phase l p σ t v := by
    have h := hue_add_right true (inc t) (sign σ • frac p) (inc v)
    rw [hue_int,mul_one] at h
    simp only [hue, show sign true = -1 from rfl, neg_one_mul] at h
    rw [h,Level.frequency]
    simp only [bracket,Pi.smul_apply,smul_eq_mul]
    ring_nf
  dual _ γ := move_frac γ
  wave l _ _ γ T f := by
    -- as in face_change
    have d : T.d f = l.addA (T.t f) * l.layout γ :=
      Equiv.ext fun ⟨a,j⟩ => T.wire f a j
    rw [d,map_mul,mul_assoc,← l.wave_move,← mul_assoc,l.wave_translate]
    rfl
  perm := perm_apply
  unitary l _ _ w γ h := by
    obtain ⟨T⟩ := l.turn γ w h
    rw [T.separation]
    exact mul_mem (perm_unitary _) (ctrl_unitary fun _ => T.unitaryU)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
