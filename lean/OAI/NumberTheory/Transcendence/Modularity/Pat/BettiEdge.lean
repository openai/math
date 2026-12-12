module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiKappa
public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiUpper
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeWhittaker
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Multiplier
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.EichlerTransport
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp

/-!
# Boundary realization

A symbol of positive degree produces a family of continuous periodic
edge functions on the real line. They detect the symbol. Among these,
the constants see an Eisenstein Hecke eigenvalue.

Use Mathlib's projective line (rational cusps), and
`MumfordTate.CForms.Eichler.automatic` to extend to real points.
-/

@[expose] public section
noncomputable section

open scoped MatrixGroups ComplexConjugate
open Matrix

namespace OAI.NumberTheory.Transcendence.Modularity.Pat.Kappa

open GLAd GLQr DP MumfordTate.CForms

/-! ## Generators of the rational group -/

def s : GLQr := sl (-ModularGroup.S)

theorem mat_s : s.val.val = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s, ModularGroup.coe_S]

@[elab_as_elim]
theorem gen {P : GLQr → Prop} (a : GLQr)
    (upper : ∀ b : GLQr, b.val 1 0 = 0 → P b)
    (swap : P s)
    (mul : ∀ b d, P b → P d → P (b * d)) : P a := by
  by_cases ha : a.val ∈ G2.B ℚ
  · exact upper _ ((G2.mem_B ..).mp ha)
  obtain ⟨b, hb, x, h⟩ := G2.bruhat a.val ha
  have bp : 0 < b.det.val := by
    have h' : 0 < a.val.det.val := a.property
    rw [h, map_mul, map_mul, G2.det_n, G2.det_w, mul_one, mul_one] at h'
    exact h'
  have sw : (s * s * s).val = G2.w ℚ := by
    apply Units.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, mat_s, G2.val_w]
    norm_num
  let c : GLQr := ⟨b, bp⟩
  rw [show a = c * (s * s * s) * GLQr.n x from Subtype.ext <| by
    rw [h, Subgroup.coe_mul, Subgroup.coe_mul, sw]; rfl]
  exact mul _ _ (mul _ _ (upper c ((G2.mem_B ..).mp hb))
    (mul _ _ (mul _ _ swap swap) swap)) (upper _ (by simp [GLQr.coe_n]))

/-! ## Rational edge -/

open OnePoint

theorem exists_sl (x : OnePoint ℚ) : ∃ a, sl a • (∞ : OnePoint ℚ) = x := by
  obtain ⟨a, rfl⟩ := x.exists_mem_SL2 ℤ
  refine ⟨a, ?_⟩
  have e : (sl a).val = SpecialLinearGroup.mapGL ℚ a := by ext; simp
  rw [← e]
  rfl

variable {m : ℕ}

/-- Value of a path from infinity to the specified cusp, at target `g`.
Well-defined by vanishing on upper triangular matrices; see `tip_at`. -/
def tip (g : GLAd) (x : OnePoint ℚ) : Sym m →ₗ[ℂ] V m :=
  let a := sl (exists_sl x).choose
  LinearMap.proj (a, (ad a)⁻¹ * g) ∘ₗ (moduleK m).toSubmodule.subtype

theorem tip_at (c : Sym m) (a g) :
    tip g (a • (∞ : OnePoint ℚ)) c = c.val (a, (ad a)⁻¹ * g) := by
  let b := sl (exists_sl (a • (∞ : OnePoint ℚ))).choose
  have hb : b • (∞ : OnePoint ℚ) = a • (∞ : OnePoint ℚ) := (exists_sl _).choose_spec
  have hb' : (a⁻¹ * b).val 1 0 = 0 := smul_infty_eq_self_iff.mp (by
    change (a⁻¹ * b) • (∞ : OnePoint ℚ) = _
    rw [mul_smul, hb, inv_smul_smul])
  change c.val (b, (ad b)⁻¹ * g) = _
  have e := (good c).mul a (a⁻¹ * b) ((ad b)⁻¹ * g)
  rw [(good c).upper _ _ hb', map_zero, add_zero,
      mul_inv_cancel_left, map_mul, map_inv, mul_assoc, mul_inv_cancel_left] at e
  exact e

theorem tip_transform (c : Sym m) (a g x) :
    tip (ad a * g) (a • x) c = c.val (a, g) + D m a (tip g x c) := by
  obtain ⟨b, rfl⟩ := exists_sl x
  rw [← mul_smul, tip_at, tip_at, (good c).mul, map_mul, _root_.mul_inv_rev,
      mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

theorem tip_shift (c : Sym m) (g x h) :
    tip g x ((Sym m).ρ h c) = tip (g * h) x c := by
  obtain ⟨a, rfl⟩ := exists_sl x
  rw [tip_at, tip_at, ← mul_assoc]
  rfl

theorem tip_bar (c : Sym m) (g x) : tip g x (bar m c) = conj ∘ tip g x c := rfl

def slopeEval (z : ℂ) : V m →ₗ[ℂ] ℂ := eval (Eichler.slope z)

theorem into_eval (z : ℂ) (v : V m) :
    Eichler.eval (Eichler.slope z) (into v) = slopeEval z v := rfl

theorem slope_continuous (v : V m) : Continuous (fun z => slopeEval z v) := by
  simp_rw [← into_eval]
  exact Eichler.continuous_eval_slope _

theorem slope_sep (v : V m) (h : ∀ x : ℚ, slopeEval x v = 0) : v = 0 := by
  apply into_injective
  rw [map_zero]
  exact funext (Eichler.eq_of_eval _ (fun _ _ => into_perm ..)
    (fun x => (into_eval x v).trans (h x)))

def ray (g : GLAd) (x : ℚ) : Sym m →ₗ[ℂ] ℂ := slopeEval x ∘ₗ tip g x

theorem ray_shift (c : Sym m) (g x h) :
    ray g x ((Sym m).ρ h c) = ray (g * h) x c :=
  congrArg (slopeEval x) (tip_shift ..)

theorem ray_bar (c : Sym m) (g x) : ray g x (bar m c) = conj (ray g x c) :=
  Eichler.eval_rat_map x (into (tip g x c)) conj

def gradient (a : GLQr) : ℚ := a.val 0 0 / a.val 1 1
def intercept (a : GLQr) : ℚ := a.val 0 1 / a.val 1 1

theorem ray_upper (c : Sym m) {a : GLQr} (ha : a.val 1 0 = 0) (g x) :
    ray (ad a * g) (gradient a * x + intercept a) c =
      (a.val 0 0 : ℂ) ^ m * ray g x c := by
  let y := gradient a * x + intercept a
  have e : a • (x : OnePoint ℚ) = y := by
    change a.val • (x : OnePoint ℚ) = _
    rw [smul_some_eq_ite, ha, zero_mul, zero_add, ite_eq_right (br_ne ha)]
    congr 1
    unfold y gradient intercept
    ring
  have row : Eichler.slope y ᵥ* matrix a = (a.val 0 0 : ℂ) • Eichler.slope x := by
    have d : (a.val 1 1 : ℂ) ≠ 0 := by exact_mod_cast br_ne ha
    ext j
    fin_cases j <;> simp [Eichler.slope, vecMul, dotProduct, Fin.sum_univ_two, matrix_entry,
      ha, y, gradient, intercept]
    field_simp
    ring
  change eval (Eichler.slope y) (tip (ad a * g) y c) = _
  rw [← e, tip_transform, (good c).upper _ _ ha, zero_add,
      D_eval, row, eval_smul]
  rfl

theorem ray_n (c : Sym m) (r : ℚ) (g x) :
    ray (ad (GLQr.n r) * g) (x + r) c = ray g x c := by
  simpa [GLQr.coe_n, gradient, intercept] using
    ray_upper c (a := GLQr.n r) (by simp [GLQr.coe_n]) g x

theorem ray_s (hm : 0 < m) (c : Sym m) (g x) :
    ray (ad s * g) x c =
      (x : ℂ) ^ m * ray g (-x⁻¹) c + slopeEval x (c.val (s, g)) := by
  change eval (Eichler.slope x) (tip (ad s * g) x c) = _
  by_cases hx : x = 0
  · have e : s • (∞ : OnePoint ℚ) = x := by
      change s.val • (∞ : OnePoint ℚ) = _
      simp [smul_infty_eq_ite, mat_s, hx]
    rw [← e, tip_at, inv_mul_cancel_left,
      hx, Rat.cast_zero, zero_pow hm.ne', zero_mul, zero_add]
    rfl
  have e : s • ((-x⁻¹ : ℚ) : OnePoint ℚ) = x := by
    change s.val • ((-x⁻¹ : ℚ) : OnePoint ℚ) = _
    simp [smul_some_eq_ite, mat_s, hx]
  have row : Eichler.slope x ᵥ* matrix s = (x : ℂ) • Eichler.slope (-x⁻¹ : ℚ) := by
    ext j
    fin_cases j <;> simp [Eichler.slope, vecMul, dotProduct, Fin.sum_univ_two, matrix_entry,
      mat_s, hx]
  rw [← e, tip_transform, map_add, D_eval, row, eval_smul, add_comm]
  rfl

theorem ray_sep (hm : 0 < m) (c : Sym m)
    (h : ∀ g x, ray g x c = 0) : c = 0 := by
  refine Subtype.ext (funext fun ⟨a, g⟩ => ?_)
  change c.val (a, g) = 0
  induction a using gen generalizing g with
  | upper a ha => exact (good c).upper a g ha
  | swap =>
    refine slope_sep _ fun x => ?_
    have e := ray_s hm c g x
    rw [h, h, mul_zero, zero_add] at e
    exact e.symm
  | mul => rw [(good c).mul]; simp [*]

/-! ## Continuous extension -/

theorem n_K (n : ℤ) : ad (GLQr.n n) ∈ K := by
  rw [ad_n, n_mem_K, map_intCast]
  exact intCast_mem _ _

private def answers (c : Sym m) (g : GLAd) : K → ℚ → ℂ :=
  fun k x => ray (k * g) x c

private theorem answers_finite (c : Sym m) (g) : Finite (Set.range (answers c g)) := by
  have := co_K.compactSpace
  refine IsLocallyConstant.range_finite ?_
  unfold answers
  have h := (((smooth m).lc c).comp_continuous
    (continuous_subtype_val.mul (continuous_const (y := g)) :
      Continuous (fun k : K => k.val * g))).comp (fun d x => ray 1 x d)
  have e : (fun k : K => fun x => ray 1 x ((Sym m).ρ (k * g) c)) =
      (fun k : K => fun x => ray (k * g) x c) :=
    funext fun _ => funext fun _ => by rw [ray_shift, one_mul]
  rw [← e]
  exact h

theorem has_edge (hm : 0 < m) (c : Sym m) (g) :
    ∃ H : ℝ → ℂ, Continuous H ∧ ∀ x : ℚ, ray g x c = H x := by
  have := answers_finite c g
  let i (k : K) : Set.range (answers c g) := ⟨_, k, rfl⟩
  have : ∃ H : ℝ → ℂ, Continuous H ∧ ∀ x : ℚ, (i 1).val x = H x := by
    refine Eichler.automatic Subtype.val hm ?_ ?_ (i 1)
    · rintro ⟨_, k, rfl⟩ r
      refine ⟨i (⟨_, K.inv_mem (n_K r)⟩ * k), fun x => ?_⟩
      dsimp [i, answers]
      rw [← ray_n c r _ x, mul_assoc, mul_inv_cancel_left]
    · rintro ⟨_, k, rfl⟩
      let l := (ad s)⁻¹ * k * g
      refine ⟨i (⟨_, K.inv_mem ((ad_mem_K s).mpr ⟨_, rfl⟩)⟩ * k),
        _, (slope_continuous (c.val (s, l))).comp Complex.continuous_ofReal, fun x => ?_⟩
      simpa [l, i, answers, mul_assoc] using ray_s hm c l x
  simpa [i, answers] using this

variable (hm : 0 < m)

/-- Continuous boundary realization. -/
def edge (hm : 0 < m) (c : Sym m) (g : GLAd) : ℝ → ℂ := (has_edge hm c g).choose

theorem edge_continuous (c : Sym m) (g) : Continuous (edge hm c g) :=
  (has_edge hm c g).choose_spec.1

theorem edge_rat (c : Sym m) (g) (x : ℚ) :
    edge hm c g x = ray g x c := ((has_edge hm c g).choose_spec.2 x).symm

theorem edge_eq {c : Sym m} {g} {H : ℝ → ℂ} (hc : Continuous H)
    (he : ∀ x : ℚ, ray g x c = H x) : edge hm c g = H :=
  Rat.denseRange_cast.equalizer (edge_continuous ..) hc
    (funext fun x => (edge_rat hm c g x).trans (he x))

theorem edge_add (c d : Sym m) (g) :
    edge hm (c + d) g = edge hm c g + edge hm d g :=
  edge_eq hm ((edge_continuous ..).add (edge_continuous ..)) (by simp [edge_rat])

theorem edge_smul (c : Sym m) (r : ℂ) (g) : edge hm (r • c) g = r • edge hm c g :=
  edge_eq hm ((edge_continuous ..).const_smul _) (by simp [edge_rat])

theorem edge_shift (c : Sym m) (g h) :
    edge hm ((Sym m).ρ h c) g = edge hm c (g * h) :=
  edge_eq hm (edge_continuous ..) (fun x => by rw [edge_rat, ray_shift])

theorem edge_bar (c : Sym m) (g) :
    edge hm (bar m c) g = fun x => conj (edge hm c g x) :=
  edge_eq hm (Complex.continuous_conj.comp (edge_continuous ..))
    (fun x => by rw [ray_bar, ← edge_rat hm])

theorem edge_periodic (c : Sym m) (g) :
    ∃ t : ℝ, t ≠ 0 ∧ Function.Periodic (edge hm c g) t := by
  have := answers_finite c g
  let f (r : ℤ) : Set.range (answers c g) := ⟨_, ⟨_, n_K r⟩, rfl⟩
  obtain ⟨r, t, h, e⟩ := Finite.exists_ne_map_eq_of_infinite f
  let u : ℚ := (t : ℚ) - r
  refine ⟨u, Rat.cast_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)), ?_⟩
  intro x
  refine Rat.denseRange_cast.induction_on x (isClosed_eq
    ((edge_continuous ..).comp (continuous_id.add continuous_const))
    (edge_continuous ..)) (fun y => ?_)
  rw [← Rat.cast_add, edge_rat, edge_rat, ← ray_n c r _ (y + u), ← ray_n c t _ y,
      add_assoc, sub_add_cancel]
  exact congrFun (congrArg Subtype.val e) _

theorem edge_bounded (c : Sym m) (g) : Bornology.IsBounded (Set.range (edge hm c g)) :=
  let ⟨_, h, e⟩ := edge_periodic hm c g
  e.isBounded_of_continuous h (edge_continuous ..)

theorem edge_upper (c : Sym m) {a : GLQr} (ha : a.val 1 0 = 0) (g) (x : ℝ) :
    edge hm c (ad a * g) (gradient a * x + intercept a : ℝ) =
      (a.val 0 0 : ℂ) ^ m * edge hm c g x := by
  refine Rat.denseRange_cast.induction_on x (isClosed_eq
    ((edge_continuous ..).comp ((continuous_const.mul continuous_id).add continuous_const))
    (continuous_const.mul (edge_continuous ..))) (fun r => ?_)
  rw [← Rat.cast_mul, ← Rat.cast_add, edge_rat, edge_rat, ray_upper c ha]

open Filter Topology

theorem edge_s (c : Sym m) (g) {x : ℝ} (hx : x ≠ 0) :
    edge hm c (ad s * g) x =
      (x : ℂ) ^ m * edge hm c g (-x⁻¹) + slopeEval x (c.val (s, g)) := by
  refine tendsto_nhds_unique_of_frequently_eq ((edge_continuous ..).tendsto x)
    ((((Complex.continuous_ofReal.tendsto _).pow m).mul
      (((edge_continuous ..).tendsto _).comp ((tendsto_id.inv₀ hx).neg))).add
      (((slope_continuous _).comp Complex.continuous_ofReal).tendsto x)) ?_
  refine (mem_closure_iff_frequently.mp (Rat.denseRange_cast x)).mono ?_
  rintro _ ⟨r, rfl⟩
  simp only [Function.comp_apply, Complex.ofReal_ratCast, id_eq]
  rw [← Rat.cast_inv, ← Rat.cast_neg, edge_rat, edge_rat, ray_s hm]

/-! ## Constants Eisenstein -/

def IsConstant (hm : 0 < m) (c : Sym m) : Prop :=
  ∀ g x y, edge hm c g x = edge hm c g y

theorem eisenstein [GLq.Hecke] {N} (hN : N ≠ 0) {q : Nat.Primes} (hq : q.val ≡ 1 [MOD N])
    {c} (hc : IsConstant hm c) (hc' : c ∈ (Sym m).Fixed (Kp N)) :
    opT (Sym m) q c = (1 + (q.val : ℂ) ^ (m + 1)) • c := by
  apply sub_eq_zero.mp
  refine ray_sep hm _ (fun g x => ?_)
  rw [map_sub, _root_.map_smul, sub_eq_zero, smul_eq_mul]
  let w (a : GLQr) := (a.val 0 0 : ℂ) ^ m
  have e : (∑ j, w (globalRep q j)) = 1 + (q.val : ℂ) ^ (m + 1) := by
    rw [Fintype.sum_option]
    simp [w, (Pat.diagonal q _).1, topEntry, pow_succ']
  have h (a) (ha : a ∈ upper) y :
      ray 1 x ((Sym m).ρ (ad a * y) c) = w a * ray 1 x ((Sym m).ρ y c) := by
    rw [ray_shift, ray_shift, one_mul, one_mul, ← edge_rat hm, ← edge_rat hm]
    exact (hc _ _ _).trans (edge_upper hm c (mem_upper.mp ha) y x)
  have E := opT_upper (Sym m) hN hq hc' (ray 1 x) w h g
  rwa [e, ray_shift, ray_shift, one_mul] at E

/-! ## Period map

Use `MumfordTate.CForms.Eichler`'s tensor primitive in divided-power
coordinates. The only additional transformation needed is for
rational upper triangular matrices.
-/

namespace Period

open UpperHalfPlane hiding I
open Complex (I)
open MeasureTheory
open CongruenceSubgroup ModularForm
open _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular

theorem global (f : A.rep (m + 2)) (g) :
    Global ((m : ℤ) + 2) (f.val g) :=
  (show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; rfl) ▸ (A.form f).isGlobal g

def integrand (f : A.rep (m + 2)) (g : GLAd) (z : ℂ) (t : ℝ) : V m :=
  f.val g (ofComplex (z + t * I)) • DP.pure m ![z + t * I, 1]

variable (f : A.rep (m + 2))

theorem at_count (g z t) (b : Bit m) :
    integrand f g z t (count b) =
      f.val g (ofComplex (z + t * I)) * Eichler.weight b (z + t * I) := by
  rw [integrand, Pi.smul_apply, smul_eq_mul, pure_count]
  rfl

theorem integrable (g) (z : ℍ) :
    IntegrableOn (integrand f g z) (Set.Ioi 0) := by
  rw [IntegrableOn, integrable_pi_iff]
  intro j
  obtain ⟨b, rfl⟩ := count_surjective j
  simp_rw [at_count]
  obtain ⟨N, _, h⟩ := (global f g).inv
  exact Eichler.prim_integrable ((global f g).bundle h) b z

def primitive (g : GLAd) (z : ℍ) : A.rep (m + 2) →ₗ[ℂ] V m where
  toFun f := (-I) • (∫ t in Set.Ioi 0, integrand f g z t)
  map_add' f f' := by
    have h : integrand (f + f') g z = fun t => integrand f g z t + integrand f' g z t :=
      funext fun _ => add_smul _ _ _
    rw [h, integral_add (integrable f g z) (integrable f' g z), smul_add]
  map_smul' r f := by
    have h : integrand (r • f) g z = fun t => r • integrand f g z t :=
      funext fun _ => mul_smul _ _ _
    rw [h, integral_smul, smul_comm]
    rfl

theorem primitive_def (g z) :
    primitive g z f = (-I) • (∫ t in Set.Ioi 0, integrand f g z t) := rfl

theorem into_primitive (g z) (b : Bit m) :
    into (primitive g z f) b = Eichler.prim (f.val g) b z := by
  rw [primitive_def]
  change -I * (∫ t in Set.Ioi 0, integrand f g z t) (count b) = _
  rw [eval_integral (integrable_pi_iff.mp (integrable f g z))]
  simp_rw [at_count]
  rfl

theorem primitive_shift (g z h) :
    primitive g z ((A.rep (m + 2)).ρ h f) = primitive (g * h) z f := rfl

variable {a : GLQr}

theorem gradient_det (ha : a.val 1 0 = 0) :
    gradient a * (a.val 1 1) ^ 2 = a.val.det.val := by
  rw [det_upper ha, gradient]; field_simp [br_ne ha]

theorem upper_integrand (ha : a.val 1 0 = 0) (g) (z : ℍ) (t : ℝ) (ht : 0 < t) :
    (gradient a : ℝ) •
      integrand f (ad a * g) (real a • z : ℍ) ((gradient a : ℝ) * t) =
    D m a (integrand f g z t) := by
  let w : ℍ := ⟨z + t * I, by simpa using add_pos z.im_pos ht⟩
  have e : ((real a • z : ℍ) : ℂ) + (((gradient a : ℝ) * t : ℝ) : ℂ) * I =
      ((real a • w : ℍ) : ℂ) := by
    rw [smul_upper ha, smul_upper ha, gradient]
    push_cast; dsimp [w]; ring
  have v : matrix a *ᵥ ![(w : ℂ), 1] =
      (a.val 1 1 : ℂ) • ![((real a • w : ℍ) : ℂ), 1] := by
    ext i
    fin_cases i <;> simp [matrix_entry, smul_upper ha, ha]
    field_simp [br_ne ha]
  rw [integrand, integrand, e, show (z : ℂ) + t * I = (w : ℂ) from rfl,
      ofComplex_apply, ofComplex_apply, (A.form f).slash_at, denom_upper ha,
      _root_.map_smul, D_pure, v, DP.pure_smul]
  rw [← smul_assoc, Complex.real_smul, Complex.ofReal_ratCast, smul_smul, pow_add]
  congr 1
  have h : (gradient a : ℂ) * (a.val 1 1 : ℂ) ^ 2 = a.val.det.val := by
    exact_mod_cast gradient_det ha
  have d : (a.val.det.val : ℂ) ≠ 0 := by exact_mod_cast a.val.det.ne_zero
  field_simp
  linear_combination (a.val 1 1 : ℂ) ^ m * f.val g w * h

theorem primitive_upper (ha : a.val 1 0 = 0) (g) (z : ℍ) :
    primitive (ad a * g) (real a • z) f = D m a (primitive g z f) := by
  have hp : 0 < (gradient a : ℝ) := by exact_mod_cast slope_pos ha
  rw [primitive_def, primitive_def, _root_.map_smul]
  congr 1
  refine Eq.trans ?_ ((D m a).toContinuousLinearMap.integral_comp_comm (integrable f g z))
  refine Eq.trans ?_ (setIntegral_congr_fun measurableSet_Ioi
    (show Set.EqOn
      (fun t => (gradient a : ℝ) • integrand f (ad a * g) (real a • z : ℍ)
        ((gradient a : ℝ) * t)) _ _ from fun _ ht => upper_integrand f ha g z _ ht))
  rw [integral_smul, integral_comp_mul_left_Ioi _ _ hp, mul_zero, smul_inv_smul₀ hp.ne']

theorem slash_sl (γ : SL(2, ℤ)) (g) :
    f.val (ad (sl γ) * g) ∣[(m : ℤ) + 2] γ = f.val g := by
  rw [(A.form f).slash_sl, show ((m + 2 : ℕ) : ℤ) = m + 2 by push_cast; rfl,
      ← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one]

def diff (a : GLQr) (g : GLAd) (z : ℍ) : A.rep (m + 2) →ₗ[ℂ] V m :=
  primitive (ad a * g) (real a • z) - D m a ∘ₗ primitive g z

theorem diff_apply (a g z) :
    diff a g z f = primitive (ad a * g) (real a • z) f - D m a (primitive g z f) := rfl

theorem diff_upper (ha : a.val 1 0 = 0) (g z) : diff a g z f = 0 := by
  rw [diff_apply, primitive_upper f ha, sub_self]

theorem diff_mul (a b g z) :
    diff (a * b) g z f = diff a (ad b * g) (real b • z) f + D m a (diff b g z f) := by
  rw [diff_apply, diff_apply, diff_apply, map_mul, map_mul, map_mul, mul_assoc, mul_smul,
      Module.End.mul_apply, map_sub]
  abel

theorem into_D_sl (γ : SL(2, ℤ)) (v : V m) (b) :
    into (D m (sl γ) v) b = ∑ b', Eichler.rep γ b b' * into v b' := by
  rw [D_apply, into_mat]
  apply Finset.sum_congr rfl
  intro c _
  change (∏ i, matrix (sl γ) (b i) (c i)) * _ = _
  simp [matrix_entry, Eichler.rep]

theorem diff_sl (γ : SL(2, ℤ)) (g z) :
    into (diff (sl γ) g z f) =
      Eichler.cross (f.val (ad (sl γ) * g)) (f.val g) γ := by
  funext b
  rw [diff_apply, map_sub, Pi.sub_apply, into_D_sl]
  have e (y w) : into (primitive y w f) = fun b => Eichler.prim (f.val y) b w :=
    funext fun b => into_primitive ..
  rw [e, e, real_sl]
  obtain ⟨N, _, h⟩ := (global f (ad (sl γ) * g)).inv
  obtain ⟨M, _, h'⟩ := (global f g).inv
  exact Eichler.prim_transform ((global f (ad (sl γ) * g)).bundle h)
    ((global f g).bundle h') γ (slash_sl f γ g) b z

theorem diff_const (a g z w) : diff a g z f = diff a g w f := by
  induction a using gen generalizing g z w with
  | upper a ha => rw [diff_upper f ha, diff_upper f ha]
  | swap =>
    apply into_injective
    rw [s, diff_sl, diff_sl]
  | mul _ _ ha hb =>
    rw [diff_mul, diff_mul, hb _ z w]
    congr 1
    exact ha ..

/-- Period discrepancy symbol. -/
def period (m : ℕ) : (A.rep (m + 2)).Hom' (Rk m) :=
  Rep.hom _ _ (LinearMap.pi fun y => diff y.1 y.2 UpperHalfPlane.I) (by
    intro h f
    funext ⟨a, g⟩
    change diff a g _ _ = diff a (g * h) _ _
    rw [diff_apply, diff_apply, primitive_shift, primitive_shift, mul_assoc])

theorem period_at (a g z) : period m f (a, g) = diff a g z f :=
  diff_const ..

theorem period_good : Good (period m f) where
  mul a b g := by
    rw [period_at f _ _ UpperHalfPlane.I, diff_mul, ← period_at, ← period_at]
  upper a g ha := diff_upper f ha g UpperHalfPlane.I

variable (smooth : (A.rep (m + 2)).IsSmooth)

def lift (smooth : (A.rep (m + 2)).IsSmooth) :
    (A.rep (m + 2)).Hom' (Sym m) :=
  toSym smooth (period m) period_good

include hm

theorem edge_rule (γ : SL(2, ℤ)) (g) (x : ℚ) :
    Eichler.edge m (f.val (ad (sl γ) * g)) x =
      (Eichler.ratCoeff γ x 0 : ℂ) ^ m *
        Eichler.edge m (f.val g) (Eichler.ratMob γ x) +
      slopeEval x (period m f (sl γ, g)) := by
  obtain ⟨N, _, h⟩ := (global f (ad (sl γ) * g)).inv
  obtain ⟨M, _, h'⟩ := (global f g).inv
  rw [← into_eval, period_at f _ _ UpperHalfPlane.I, diff_sl]
  exact Eichler.edge_transform ((global f (ad (sl γ) * g)).bundle h) hm
    ((global f g).bundle h') γ (slash_sl f γ g) x

/-- The continuity construction recovers exactly the analytic edge. -/
theorem edge_lift (g) : edge hm (lift smooth f) g =
    fun x : ℝ => Eichler.edge m (f.val g) x := by
  obtain ⟨N, _, h⟩ := (global f g).inv
  refine edge_eq hm ((Eichler.edge_continuousOn ((global f g).bundle h) hm).comp_continuous
    Complex.continuous_ofReal (by simp [Eichler.closedH])) (fun x => ?_)
  obtain ⟨a, ha⟩ := exists_sl x
  have hx : Eichler.ratCoeff a x 0 = 0 := by
    change (sl a).val • (∞ : OnePoint ℚ) = x at ha
    rw [smul_infty_eq_ite] at ha
    split at ha
    · simp at ha
    rename_i hd
    have e := (div_eq_iff hd).mp (OnePoint.coe_injective ha)
    exact sub_eq_zero.mpr (by simpa using e)
  have e := edge_rule hm f a ((ad (sl a))⁻¹ * g) x
  rw [mul_inv_cancel_left, hx, Rat.cast_zero, zero_pow hm.ne', zero_mul, zero_add] at e
  change slopeEval x (tip g x (lift smooth f)) = Eichler.edge m (f.val g) _
  rw [Complex.ofReal_ratCast, e, ← ha, tip_at]
  rfl

end Period

end OAI.NumberTheory.Transcendence.Modularity.Pat.Kappa
