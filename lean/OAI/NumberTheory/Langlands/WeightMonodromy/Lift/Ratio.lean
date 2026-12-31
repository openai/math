module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Narrow
public import OAI.ArithmeticGeometry.Langlands.FF.B.LogTeich
public import OAI.ArithmeticGeometry.Langlands.FF.Scalar

/-!
# The period ratio

Twists near the identity act on polynomials in the log variable.
The resulting ratio is independent of that variable and is a Frobenius
eigenvector. It gives the expected answer at near-identity Galois twists.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands.FF Polynomial Filter Topology

variable {p : ℕ} [Fact p.Prime]

namespace Twist

local notation "K" => Tilt p (Cp p)
local notation "c" => Subtype.val (Tilt.pFlat p)

lemma c_ne_zero : c ≠ 0 := by
  refine norm_pos_iff.mp ?_
  change 0 < ‖Tilt.pFlat p‖
  rw [Tilt.norm_pFlat]
  exact inv_pos.mpr (p_pos p)

variable (g : Twist p)

def delta : K := g.hom c / c

lemma eventual_delta {r : ℝ} (hr : 0 < r) :
    ∀ᶠ g : Twist p in 𝓝 1, ‖g.delta - 1‖ < r := by
  have : Continuous (delta (p := p)) := (continuous_hom _).div_const _
  exact (isOpen_lt (this.sub continuous_const).norm continuous_const).mem_nhds
    (by simpa [delta, div_self c_ne_zero])

variable [Theory]

def shift : Plus p := B.logTeich p .allPlus g.delta

def act : (Plus p)[X] →+* (Plus p)[X] :=
  eval₂RingHom (C.comp (g.mapB _).toRingHom) (X + C g.shift)

lemma act_gal (σ : Gp p) : (gal σ).act = Frame.galois p σ := rfl

@[simp] lemma act_C (x) : g.act (C x) = C (g.mapB _ x) := by simp [act]

@[simp] lemma act_X : g.act X = X + C g.shift := by simp [act]

lemma derivative_act (q) : derivative (g.act q) = g.act (derivative q) := by
  induction q using Polynomial.induction_on with
  | C => simp
  | add _ _ h k => rw [map_add, map_add, h, k, map_add, map_add]
  | monomial a n h =>
    rw [pow_succ, ← mul_assoc]
    generalize C n * X ^ a = q at *
    rw [map_mul, derivative_mul, h, derivative_mul]
    simp

private lemma phi_C (x) : Frame.phi p (C x) = C (B.frob p _ x) := by simp [Frame.phi]

private lemma phi_X : Frame.phi p X = (p : (Plus p)[X]) * X := by simp [Frame.phi]

lemma phi_act (hd : ‖g.delta - 1‖ < 1) (q) :
    Frame.phi p (g.act q) = g.act (Frame.phi p q) := by
  change ((Frame.phi p).comp g.act) q = (g.act.comp (Frame.phi p)) q
  refine DFunLike.congr_fun (Polynomial.ringHom_ext (fun x => ?_) ?_) q
  · rw [RingHom.comp_apply, RingHom.comp_apply, act_C, phi_C, phi_C, act_C]
    exact congrArg C (B.map_phi x).symm
  · rw [RingHom.comp_apply, RingHom.comp_apply, act_X, map_add, phi_X, phi_C,
      show B.frob p _ g.shift = p * g.shift from B.frob_logTeich hd,
      map_mul, map_natCast, map_mul, map_natCast, act_X, mul_add]

omit [Theory] in
private lemma norm_fixed (n : ℕ) (hn : 0 < n) (x : K) (hx : x ^ (p^n) = x) :
    ‖x‖ = 0 ∨ ‖x‖ = 1 := by
  have hp := one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p^n ≠ 0)
  by_cases h : ‖x‖ = 0
  · exact .inl h
  right
  have he := congrArg norm hx
  rw [norm_pow, hk, pow_succ] at he
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by omega : k ≠ 0)).mp (by
    rw [one_pow]; exact (mul_eq_right₀ h).mp he)

lemma eventual_mapB [Theta] [ScalarTheory] (z) (hz : Frame.FiniteFrob p z) :
    ∀ᶠ g : Twist p in 𝓝 1, mapB g _ z = z := by
  obtain ⟨n, hn, hz⟩ := hz
  have h := fixed_frob_pow n hn _ hz
  clear hz
  induction h using Submodule.span_induction with
  | mem z h =>
    obtain ⟨x, hx, rfl⟩ := h
    change x ^ (p^n) = x at hx
    filter_upwards [Metric.tendsto_nhds.mp ((continuous_hom x).tendsto 1) 1 zero_lt_one] with g hg
    rw [one_hom, dist_eq_norm] at hg
    have e : g.hom x = x := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      exact (norm_fixed n hn _ (by rw [sub_pow_char_pow, ← map_pow, hx])).resolve_right hg.ne
    rw [mapB, B.map_teich x _, e]
    intro _
    rcases norm_fixed n hn x hx with h|h <;> simp [h]
  | zero => exact .of_forall fun _ => map_zero _
  | add _ _ _ _ h k =>
    filter_upwards [h, k] with g hg kg
    rw [map_add, hg, kg]
  | smul _ _ _ h =>
    filter_upwards [h] with g hg
    rw [map_smul, hg]


end Twist

namespace Frame

variable [Theory] {ι : Type} [Fintype ι] [DecidableEq ι]
  {ρ : Gp p → Matrix ι ι ℚ_[p]} {w : ℕ} (b : Frame ρ w) (g : Twist p)

omit [DecidableEq ι] in
private lemma deriv_mul (A B : Matrix ι ι (Plus p)[X]) :
    (A * B).map derivative = A.map derivative * B + A * B.map derivative := by
  apply Matrix.ext
  simp [Matrix.mul_apply, derivative_mul, Finset.sum_add_distrib]

/-- Local period ratio, for use near the identity. -/
def ratio : Matrix ι ι (Plus p) :=
  (b.Q * b.P.map g.act).map constantCoeff

lemma ratio_constant (hN : (b.N.map C).map g.act = b.N.map C) :
    b.Q * b.P.map g.act = (b.ratio g).map C := by
  have dP : (b.P.map g.act).map derivative = b.N.map C * b.P.map g.act := by
    rw [show (b.P.map g.act).map derivative = (b.P.map derivative).map g.act from
      Matrix.ext fun _ _ => g.derivative_act _, b.derivative_P, Matrix.map_mul, hN]
  have d : (b.Q * b.P.map g.act).map derivative = 0 := by
    rw [deriv_mul, b.derivative_Q, dP, neg_mul, ← mul_assoc, neg_add_cancel]
  have : CharZero (Plus p) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  exact Matrix.ext fun i j => eq_C_of_derivative_eq_zero (congrFun (congrFun d i) j)

lemma ratio_frob (hd : ‖g.delta - 1‖ < 1)
    (hc : b.Q * b.P.map g.act = (b.ratio g).map C)
    (hF : (b.F.map C).map g.act = b.F.map C) (i j : ι) :
    B.frob p _ (b.ratio g i j) = p^w * b.ratio g i j := by
  have hP : b.F.map C * (b.P.map g.act).map (phi p) = b.P.map g.act := by
    have e : (b.P.map g.act).map (phi p) = (b.P.map (phi p)).map g.act :=
      Matrix.ext fun _ _ => g.phi_act hd _
    rw [e, ← hF, ← Matrix.map_mul, b.phi_P]
  have h : ((b.ratio g).map C).map (phi p) =
      (p : ℚ_[p]) ^ w • (b.ratio g).map C := by
    rw [← hc, Matrix.map_mul, b.phi_Q, smul_mul_assoc, mul_assoc, hP]
  have he := congrFun (congrFun h i) j
  rw [Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, Twist.phi_C,
    Algebra.smul_def, map_pow, map_natCast] at he
  apply C_injective
  rw [map_mul, map_pow, map_natCast, he]

local notation "t₀" => t p (Cp p) Region.allPlus

lemma eventual_ratio_gal :
    ∀ᶠ σ in 𝓝 1,
      b.ratio (Twist.gal σ) = t₀ ^ w • (ρ σ).map (algebraMap _ _) := by
  filter_upwards [b.galois_P] with σ hσ
  rw [ratio, Twist.act_gal, hσ, ← mul_assoc, b.left, smul_mul_assoc, one_mul]
  refine Matrix.ext fun i j => ?_
  simp [-map_pow]

/-- Pointwise properties near 1. -/
structure Nice : Prop where
  const : b.Q * b.P.map g.act = (b.ratio g).map C
  eigen (i j) : B.frob p _ (b.ratio g i j) = p^w * b.ratio g i j
  gal (σ) (e : g = Twist.gal σ) :
    b.ratio g = t₀ ^ w • (ρ σ).map (algebraMap _ _)

lemma eventual_nice [Theta] [ScalarTheory] : ∀ᶠ g in 𝓝 1, b.Nice g := by
  have h := b.eventual_ratio_gal
  rw [Twist.isEmbedding_gal.isInducing.nhds_eq_comap, map_one] at h
  obtain ⟨_, h, hk⟩ := h
  filter_upwards [h, Twist.eventual_delta zero_lt_one,
    eventually_all.mpr fun i => eventually_all.mpr fun j => Twist.eventual_mapB _ (b.finite_F i j),
    eventually_all.mpr fun i => eventually_all.mpr fun j => Twist.eventual_mapB _ (b.finite_N i j)]
    with g hg hd hF hN
  have hc := b.ratio_constant g (Matrix.ext fun i j => by simp [hN])
  refine ⟨hc, b.ratio_frob g hd hc (Matrix.ext fun i j => by simp [hF]), ?_⟩
  rintro σ rfl
  exact hk hg

variable {b g}

/-- Evaluate at any logarithm in any ring. -/
lemma Nice.eval (hn : b.Nice g)
    {R : Type} [CommRing R] (f : Plus p →+* R) (x : R) :
    (b.ratio g).map f =
      b.Q.map (eval₂RingHom f x) *
        b.P.map (eval₂RingHom (f.comp (g.mapB _).toRingHom) (x + f g.shift)) := by
  let l := eval₂RingHom f x
  have e : eval₂RingHom (f.comp (g.mapB _).toRingHom) (x + f g.shift) = l.comp g.act :=
    Polynomial.ringHom_ext (fun a => by simp [l]) (by simp [l])
  rw [e]
  change _ = _ * (b.P.map g.act).map l
  rw [← Matrix.map_mul, hn.const]
  exact Matrix.ext fun _ _ => by simp

end Frame
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
