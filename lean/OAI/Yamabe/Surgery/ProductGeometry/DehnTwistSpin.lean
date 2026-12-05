module

public import OAI.Yamabe.Surgery.ProductGeometry.DehnTwistSpinData
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module
import OAI.Yamabe.Surgery.CalibrationTestBound
import OAI.Yamabe.Surgery.CoframeLineIdentities
import OAI.Yamabe.Surgery.CoframeWedgePoint
import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCollar
import OAI.Yamabe.Manifolds.Alternating.ScalarWedge
import OAI.Yamabe.Manifolds.FormWedge
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.TorusDifferential

namespace OAI

set_option autoImplicit false

namespace Yamabe.Surgery.ProductGeometry.DehnTwist

open Yamabe.Manifolds Set
open scoped ContDiff

namespace Coframe

/-! ## Names for parts of the coframe formula -/

noncomputable section

abbrev Z := Cyl × Cyl

def p (z : Z) := z.1.1
def u (z : Z) := z.2.1

def dp : Alternating V ℝ 1 := Cyl.dp.pull (ContinuousLinearMap.fst ℝ _ _)
def dt : Alternating V ℝ 1 := Cyl.dt.pull (ContinuousLinearMap.fst ℝ _ _)
def H (L : ℝ) (z : Z) := hyperH L (p z)

def β (g b : ℝ → ℝ) (z : Z) : Alternating V ℝ 1 :=
  dt + (b (u z) * deriv g (p z)) • dp

def e (L : ℝ) (g b : ℝ → ℝ) (z : Z) : Alternating V ℂ 1 :=
  complexPair ((H L z)⁻¹ • dp) (H L z • β g b z)

def k (L : ℝ) (g G b : ℝ → ℝ) (z : Z) : Alternating V ℂ 1 :=
  (H L z * deriv g (p z)) • complexPair dp 0 + G (p z) • e L g b z

def n (L : ℝ) (g G b : ℝ → ℝ) (z : Z) : Alternating V ℂ 2 :=
  Complex.I • (db b (u z) ⋏ᵣ k L g G b z)

theorem spin_eq (L : ℝ) (g G b : ℝ → ℝ) (z : Z) :
    spin L g G b z = SurfaceCalibration.ofFrame (e L g b z) 1 0 (n L g G b z) := rfl

theorem H_ne {L : ℝ} {z : Z} (h : 0 < p z ^ 2 + L ^ 2) :
    H L z ≠ 0 := (Real.sqrt_pos.mpr h).ne'

end

/-! ## Algebraic identities -/

section
variable {L : ℝ} {g G b : ℝ → ℝ} {z : Z}

/-! Area identities -/

theorem area_formula :
    (spin L g G b z).area = ((H L z)⁻¹ • dp) ⋏ᵣ (H L z • dt) := by
  change complexArea (e L g b z) = _
  rw [complexArea, e, rePart_complexPair, imPart_complexPair]
  simp [β, Alternating.scalarWedge_self_odd dp odd_one]

theorem area :
    (spin L g G b z).area =
      (hyper L z.1.1).area.pull (ContinuousLinearMap.fst ℝ _ _) := by
  rw [area_formula]
  change _ = Alternating.pull _ (complexArea (complexPair ((H L z)⁻¹ • Cyl.dp) (H L z • Cyl.dt)))
  rw [complexArea, rePart_complexPair, imPart_complexPair, Alternating.pull_scalarWedge]
  rfl

theorem area_std (h : 0 < p z ^ 2 + L^2) :
    (spin L g G b z).area = dp ⋏ᵣ dt := by
  rw [area_formula, Alternating.scalarWedge_smul_left, Alternating.scalarWedge_smul_right, inv_smul_smul₀ (H_ne h)]

/-! Torsion identity -/

theorem re_wed (a : Alternating V ℝ 1) (b : Alternating V ℂ 1) :
    rePart (a ⋏ᵣ b) = a ⋏ᵣ rePart b :=
  Alternating.map_scalarWedge _ _ _

theorem im_wed (a : Alternating V ℝ 1) (b : Alternating V ℂ 1) :
    imPart (a ⋏ᵣ b) = a ⋏ᵣ imPart b :=
  Alternating.map_scalarWedge _ _ _

theorem flip_wed (a b : Alternating V ℝ 1) : a ⋏ᵣ b = -(b ⋏ᵣ a) := by
  simpa using Alternating.scalarWedge_comm a b

/-- Exterior derivative of the imaginary component H β. -/
noncomputable def curl (L : ℝ) (g b : ℝ → ℝ) (z : Z) : Alternating V ℝ 2 :=
  (((p z / H L z) • dp) ⋏ᵣ β g b z) +
  H L z • (db b (u z) ⋏ᵣ (deriv g (p z) • dp))

theorem torsion_id :
    complexPair 0 (curl L g b z) +
      Complex.I • ((p z • β g b z + G (p z) • db b (u z)) ⋏ᵣ e L g b z) =
    n L g G b z := by
  unfold n k e curl
  apply complex_ext
  · simp [rePart_add, rePart_smul, rePart_smul_real, imPart_smul_real,
      re_wed, im_wed, Alternating.scalarWedge_self_odd (β g b z) odd_one]
  · simp [imPart_add, imPart_smul, imPart_smul_real, rePart_smul_real,
      re_wed, im_wed, flip_wed (β g b z) dp, div_eq_mul_inv]
    module

end

/-! ## Scalar first jets -/

section
open Filter Topology

structure ScalarJet (f : Z → ℝ) (a : Alternating V ℝ 1) (z : Z) : Prop where
  sa : SmoothAt ⊤ f z
  equation : Alternating.of1 (diff f z) = a

variable {L : ℝ} {z : Z}

theorem chainAt {f : Z → ℝ} {a : Alternating V ℝ 1} {g : ℝ → ℝ} {r : ℝ}
    (h : ScalarJet f a z) (hg : SmoothAt ⊤ g (f z)) (hd : HasDerivAt g r (f z)) :
    ScalarJet (g ∘ f) (r • a) z := by
  refine ⟨hg.comp h.sa, ?_⟩
  rw [diff_comp (hg.of_le le_top) (h.sa.of_le le_top), diff_selfModel,
    hd.hasFDerivAt.fderiv, ← h.equation]
  apply ContinuousAlternatingMap.ext
  intro v
  change diff f z (v 0) * r = r * _
  exact mul_comm _ _

theorem ScalarJet.chain {f : Z → ℝ} {a : Alternating V ℝ 1} {g : ℝ → ℝ}
    (h : ScalarJet f a z) (hg : ContDiff ℝ ∞ g) :
    ScalarJet (fun y => g (f y)) (deriv g (f z) • a) z :=
  chainAt h (smooth_iff.mpr hg).smoothAt ((hg.differentiable (by simp) _).hasDerivAt)

theorem jet_p (z : Z) : ScalarJet p dp z := by
  refine ⟨smoothAt_fst.fst, ?_⟩
  unfold p
  rw [diff_fst smoothAt_fst, diff_prod1]
  rfl

theorem jet_b {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (z : Z) :
    ScalarJet (fun y => b (u y)) (db b (u z)) z := by
  have hu : ScalarJet u (Cyl.dp.pull (ContinuousLinearMap.snd ℝ _ _)) z := by
    refine ⟨smoothAt_snd.fst, ?_⟩
    unfold u
    rw [diff_fst smoothAt_snd, diff_prod2]
    rfl
  exact hu.chain hb

theorem jet_H (h : 0 < p z ^ 2 + L^2) :
    ScalarJet (H L) ((p z / H L z) • dp) z := by
  apply chainAt (g := hyperH L) (jet_p z)
  · unfold hyperH
    refine SmoothAt.of_contDiffOn ?_
      (show {x | 0 < x^2 + L^2} ∈ 𝓝 (p z) from
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds h)
    exact ContDiffOn.sqrt (by fun_prop) fun _ hx => ne_of_gt hx
  · have hh := ((((hasDerivAt_id' (p z)).pow 2).add_const (L^2)).sqrt h.ne')
    convert hh using 1
    · rfl
    unfold H hyperH
    simp only [Pi.pow_apply]
    ring

theorem jet_H_inv (h : 0 < p z ^ 2 + L^2) :
    ∃ c : ℝ, ScalarJet (fun y => (H L y)⁻¹) (c • dp) z := by
  have hi : SmoothAt ⊤ (fun x : ℝ => x⁻¹) (H L z) :=
    SmoothAt.of_contDiffOn (contDiffOn_id.inv (fun _ hx => hx)) (compl_singleton_mem_nhds (H_ne h))
  have h' := chainAt (jet_H h) hi (hasDerivAt_inv (H_ne h))
  rw [smul_smul] at h'
  exact ⟨_, h'⟩

end

/-! ## Matching endpoints -/

section
variable {L : ℝ} {g G b : ℝ → ℝ} {z : Z}

theorem endpoint (d : V →L[ℝ] (ℝ × ℝ))
    (hp : Cyl.dp.pull d = dp)
    (ht : Cyl.dt.pull d = β g b z)
    (hn : n L g G b z = 0) :
    spin L g G b z = (hyper L (p z)).pull d := by
  rw [spin_eq, hn, hyper, SurfaceCalibration.pull_ofFrame, pull_complexPair,
    Alternating.pull_smul, Alternating.pull_smul, hp, ht, Alternating.pull_zero, Alternating.pull_zero]
  rfl

theorem n_zero (hd : deriv b (u z) = 0) : n L g G b z = 0 := by
  simp [n, db, hd]

theorem endpoint_zero
    (h : (b (u z) = 0 ∧ deriv b (u z) = 0) ∨
      (deriv g (p z) = 0 ∧ G (p z) = 0)) :
    spin L g G b z =
      (hyper L (p z)).pull (ContinuousLinearMap.fst ℝ _ _) := by
  refine endpoint _ rfl ?_ ?_
  · change dt = _
    rcases h with h | h <;> simp [β, h.1]
  · rcases h with h | h
    · exact n_zero h.2
    · simp [n, k, h.1, h.2]

theorem smooth_rotate (hg : ContDiff ℝ ∞ g) :
    Smooth ⊤ (rotate g) := fun _ =>
  smoothAt_fst.prodMk (smoothAt_snd.add_circle (((smooth_iff.mpr hg).smoothAt.comp smoothAt_fst).coe_circle))

def t (z : Z) : UnitAddCircle := z.1.2

theorem endpoint_one
    (hg : ContDiff ℝ ∞ g)
    (hb : b (u z) = 1)
    (hd : deriv b (u z) = 0) :
    spin L g G b z =
      (hyper L (p z)).pull (diff (rotate g ∘ Prod.fst) z) := by
  have ht : SmoothAt 1 t z := smoothAt_fst.snd
  have hj := (jet_p z).chain hg
  let s := fun y : Z => (g (p y) : UnitAddCircle)
  have hs : SmoothAt 1 s z := (hj.sa.of_le le_top).coe_circle
  rw [show rotate g ∘ Prod.fst = (fun y => (p y, t y + s y)) from rfl,
    diff_prodMk ((jet_p z).sa.of_le le_top) (ht.add_circle hs)]
  refine endpoint _ (jet_p z).equation ?_ (n_zero hd)
  change Alternating.of1 (diff (fun y => t y + s y) z) = β g b z
  rw [diff_add_circle ht hs]
  unfold s
  rw [diff_coe_circle_comp (hj.sa.of_le le_top), β, hb, one_mul, ← hj.equation]
  unfold t
  rw [diff_snd smoothAt_fst, diff_prod1]
  rfl

end

/-!
## Exterior derivatives for spin

Writing β = dt + b dg, e = dp/H + i H β, take connection
α = p β + G db (= p dt + d(bG)). Since dG = p dg and
dβ = db ∧ dg, we get

* dα = dp ∧ dt, matching the area;
* de + i α∧e = i db ∧ (H g' dp + G e).

This proves regularity.
-/

section
open Filter Topology
variable {z : Z}

/-- Value of dr at z. -/
structure FormJet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Form Z F 1) (dw : Alternating V F 2) (z : Z) : Prop where
  va : ((1 : VectorBundle Z F).forms 1).SmoothSectionAt ⊤ w z
  equation : exteriorDerivative w z = dw

theorem FormJet.congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Form Z F 1} {a b} (h : FormJet w a z) (he : a = b) : FormJet w b z :=
  he ▸ h

theorem FormJet.smoothFormFamilyAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Form Z F 1} {dw} (h : FormJet w dw z)
    {P : Type} [TopologicalSpace P] [Space P] (a : P) :
    SmoothFormFamilyAt (fun _ : P => w) a z :=
  Bundle.SmoothSectionAt.pull (p := Prod.snd) (y := (a, z)) h.va smoothAt_snd

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t : Form Z F 1} {ds dt' : Alternating V F 2}

theorem FormJet.add (hs : FormJet s ds z) (ht : FormJet t dt' z) :
    FormJet (fun y => s y + t y) (ds + dt') z := by
  refine ⟨hs.va.add ht.va, ?_⟩
  rw [exteriorDerivative_add (hs.va.of_le le_top) (ht.va.of_le le_top), hs.equation, ht.equation]

end

section
variable {s t : Form Z ℝ 1} {ds dt' : Alternating V ℝ 2}

theorem FormJet.post (hs : FormJet s ds z) (L : ℝ →L[ℝ] ℂ) :
    FormJet (fun y => Alternating.map L (s y)) (Alternating.map L ds) z := by
  refine ⟨Bundle.SmoothSectionWithin.alternatingTensors_map_one hs.va smoothWithin_const, ?_⟩
  rw [exteriorDerivative_map_const (hs.va.of_le le_top), hs.equation]

theorem FormJet.pair (hs : FormJet s ds z) (ht : FormJet t dt' z) :
    FormJet (fun y => complexPair (s y) (t y)) (complexPair ds dt') z :=
  (hs.post Complex.ofRealCLM).add (ht.post (Complex.I • Complex.ofRealCLM))

theorem ScalarJet.smul {f : Z → ℝ} {a}
    (hf : ScalarJet f a z) (hs : FormJet s ds z) :
    FormJet (fun y => f y • s y) ((a ⋏ᵣ s z) + f z • ds) z := by
  refine ⟨hs.va.smul hf.sa, ?_⟩
  rw [exteriorDerivative_smul (hf.sa.of_le le_top) (hs.va.of_le le_top), hf.equation, hs.equation]
  rfl

theorem closed_d {f : Z → ℝ} (hf : ∀ y, ScalarJet f (s y) y) (z : Z) :
    FormJet s 0 z := by
  let ω₀ : Form Z ℝ 0 := fun y => Alternating.of0 (f y)
  have ha : ((1 : VectorBundle Z ℝ).forms 0).SmoothSectionAt ⊤ ω₀ z :=
    Bundle.SmoothSectionWithin.alternatingTensors_of0 (Q := (1 : VectorBundle Z ℝ)) (hf z).sa _
  rw [show s = exteriorDerivative ω₀ from funext fun y => ((exteriorDerivative_of0 f).trans (hf y).equation).symm]
  exact ⟨ha.exteriorDerivative, exteriorDerivative_exteriorDerivative (ha.of_le le_top)⟩

end

theorem closed_dp (z : Z) : FormJet (fun _ => dp) 0 z :=
  closed_d jet_p z

theorem closed_dt (z : Z) : FormJet (fun _ => dt) 0 z := by
  have hpull : pullForm (Prod.fst : Z → Cyl) (fun _ => Cyl.dt) = fun _ => dt := by
    funext y
    change Alternating.pull (diff Prod.fst y) _ = _
    rw [diff_prod1]
    rfl
  rw [← hpull]
  have ha := Cyl.vsm_dt z.1
  refine ⟨ha.pullForm_one smoothAt_fst, (exteriorDerivative_pullForm (ha.of_le le_top) smoothAt_fst).trans ?_⟩
  rw [pullForm, pullFormWithin, Cyl.dr_dt, Alternating.pull_zero]

noncomputable def connection (g G b : ℝ → ℝ) : Form Z ℝ 1 :=
  fun y => p y • β g b y + G (p y) • db b (u y)

variable {L : ℝ} {g G b : ℝ → ℝ}

section
variable (hg : ContDiff ℝ ∞ g) (hb : ContDiff ℝ ∞ b)
include hg hb

theorem jet_beta (z : Z) :
    FormJet (β g b) (db b (u z) ⋏ᵣ (deriv g (p z) • dp)) z := by
  have h : FormJet (fun y => deriv g (p y) • dp) 0 z :=
    closed_d (fun y => (jet_p y).chain hg) z
  unfold β
  simpa only [mul_smul, smul_zero, add_zero, zero_add] using
    (closed_dt z).add ((jet_b hb z).smul h)

theorem jet_e (hz : 0 < p z ^ 2 + L^2) :
    FormJet (e L g b) (complexPair 0 (curl L g b z)) z := by
  obtain ⟨c, hc⟩ := jet_H_inv hz
  have h : FormJet (fun y => (H L y)⁻¹ • dp) 0 z :=
    (hc.smul (closed_dp z)).congr (by simp [Alternating.scalarWedge_self_odd dp odd_one])
  exact h.pair ((jet_H hz).smul (jet_beta hg hb z))

variable (hG : ContDiff ℝ ∞ G) (hd : ∀ p, deriv G p = p * deriv g p)
include hG hd

theorem jet_connection (z : Z) :
    FormJet (connection g G b) (dp ⋏ᵣ dt) z := by
  have h : FormJet (fun y => db b (u y)) 0 z := closed_d (jet_b hb) z
  refine (((jet_p z).smul (jet_beta hg hb z)).add (((jet_p z).chain hG).smul h)).congr ?_
  simp [β, hd, Alternating.scalarWedge_self_odd dp odd_one, Alternating.scalarWedge_comm dp (db b _)]
  module

theorem law (hz : 0 < p z ^ 2 + L^2) :
    SurfaceCalibration.FrameIdentities (spin L g G b) (e L g b) (connection g G b) z where
  weight_pos := zero_lt_one
  logDerivative := by
    change 0 = Alternating.of1 (diff (fun _ => Real.log 1) z)
    rw [diff_const]
    rfl
  curvature := (jet_connection hg hb hG hd z).equation.trans (area_std hz).symm
  frame := by
    have ht : SurfaceCalibration.weightedTorsion (e L g b) (connection g G b) 0 z = n L g G b z := by
      rw [SurfaceCalibration.weightedTorsion, (jet_e hg hb hz).equation, Alternating.scalarWedge_zero_left, add_zero]
      exact torsion_id
    exact congrArg (SurfaceCalibration.ofFrame _ _ _) ht.symm

end

theorem regular {P : Type} [TopologicalSpace P] [Space P]
    (hg : ContDiff ℝ ∞ g)
    (hG : ContDiff ℝ ∞ G)
    (hd : ∀ p, deriv G p = p * deriv g p)
    (hb : ContDiff ℝ ∞ b)
    (hz : 0 < p z ^ 2 + L^2) (a : P) :
    SurfaceCalibration.RegularAt (fun _ : P => spin L g G b) a z := by
  refine ⟨fun _ => e L g b, fun _ => connection g G b, {
    smoothWeight := smoothAt_const (y := (1:ℝ))
    smoothFirst := ?_
    smoothConnection := ?_
    laws := ?_
  }⟩
  · exact (jet_e hg hb hz).smoothFormFamilyAt a
  · exact (jet_connection hg hb hG hd z).smoothFormFamilyAt a
  · have h : Continuous (fun y : P × Z => p y.2 ^ 2 + L^2) := by unfold p; fun_prop
    filter_upwards [h.continuousAt (x := (a, z)) |>.eventually (lt_mem_nhds hz)] with y hy
    exact law hg hb hG hd hy

end

/-!
## Estimates

The frame differs by a shear of size b H² g', bounded on compact p
sets independently of the cutoff function b. Likewise the coefficient
one-form wedged with db in the torsion formula has a uniform bound.
-/

section
open scoped RealInnerProductSpace
variable {L : ℝ} {g G b : ℝ → ℝ} {z : Z}

theorem square (x y r : ℝ) :
    x^2 + (y + r*x)^2 ≤ (3 + 2*r^2) * (x^2 + y^2) := by
  nlinarith [sq_nonneg (y - r*x), sq_nonneg (r*y)]

theorem metric_num (x y H t a C : ℝ) (hH : H ≠ 0)
    (hC : 3 + 2*(t*H^2*a)^2 ≤ C) :
    (H⁻¹*x)^2 + (H*(y + t*a*x))^2 ≤ C * ((H⁻¹*x)^2 + (H*y)^2) := by
  rw [show H*(y+t*a*x) = H*y + (t*H^2*a)*(H⁻¹*x) by field_simp]
  exact (square _ _ _).trans (mul_le_mul_of_nonneg_right hC (by positivity))

theorem gram_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : Alternating E ℝ 1) (v : E) :
    complexGram (complexPair a b) v v = a (fun _ => v)^2 + b (fun _ => v)^2 := by
  let x := fun _ : Fin 1 => v
  change ⟪complexPair a b x, complexPair a b x⟫ = a x ^ 2 + b x ^ 2
  rw [complexPair_apply, real_inner_self_eq_norm_sq, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

theorem metric_spin {C : ℝ} (hH : H L z ≠ 0)
    (hC : 3 + 2*(b (u z) * H L z ^ 2 * deriv g (p z))^2 ≤ C) (v : V) :
    (spin L g G b z).metric v v ≤ C * (hyper L z.1.1).metric v.1 v.1 := by
  change complexGram (e L g b z) v v ≤ C * complexGram (complexPair _ _) v.1 v.1
  rw [e, gram_pair, gram_pair]
  exact metric_num (dp (fun _ => v)) (dt (fun _ => v)) _ _ _ _ hH hC

theorem k_bound (hH : H L z ≠ 0)
    {m : Gram V} (hm : ∀ v, (spin L g G b z).metric v v ≤ m v v) :
    UnitBallBound m (|H L z ^ 2 * deriv g (p z)| + |G (p z)|) (k L g G b z) := by
  have he := (UnitBallBound.complexGram (e L g b z)).mono_gram hm
  have h₁ := he.rePart.complex.smul (H L z ^ 2 * deriv g (p z))
  rw [e, rePart_complexPair, complex_smul_real, smul_smul, mul_one,
    show H L z ^ 2 * deriv g (p z) * (H L z)⁻¹ = H L z * deriv g (p z) by field_simp] at h₁
  rw [k, complexPair, complex_zero, smul_zero, add_zero]
  exact h₁.add (by simpa using he.smul (G (p z)))

theorem wed {a : Alternating V ℝ 1} {b : Alternating V ℂ 1} {m : Gram V} {r s : ℝ}
    (ha : UnitBallBound m r a) (hb : UnitBallBound m s b) :
    UnitBallBound m ((2*s)*r) (a ⋏ᵣ b) := by
  intro v hv
  have h (i j) : ‖a.to1 (v i) • b.to1 (v j)‖ ≤ r*s := by
    rw [norm_smul]
    exact mul_le_mul ((UnitBallBound.one_iff _).mp ha _ (hv i))
      ((UnitBallBound.one_iff _).mp hb _ (hv j)) (norm_nonneg _) ha.nonneg
  rw [Alternating.scalarWedge_one_one, show 2*s*r = r*s + r*s by ring]
  exact (norm_sub_le _ _).trans (add_le_add (h _ _) (h _ _))

theorem bound_at {C : ℝ} (hH : H L z ≠ 0)
    (hC : 3 + 2*(b (u z) * H L z ^ 2 * deriv g (p z))^2 ≤ C)
    (hT : 2 * (|H L z ^ 2 * deriv g (p z)| + |G (p z)|) ≤ C) :
    SpinBound C L g G b z := by
  refine ⟨metric_spin hH hC, ?_⟩
  intro m δ hδ hm hd en hen
  rw [spin_eq] at hen
  change en ∈ phaseOrbit (e L g b z) (n L g G b z) at hen
  obtain ⟨c, hc, rfl⟩ := hen
  have h := ((wed hd (k_bound hH hm)).smul_complex Complex.I).smul_complex c
  rw [hc, Complex.norm_I, one_mul, one_mul] at h
  exact h.mono (mul_le_mul_of_nonneg_right hT hδ)

theorem bound (L : ℝ)
    (hg : ContDiff ℝ ∞ g)
    (hG : ContDiff ℝ ∞ G)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ C ≥ 1, ∀ (b : ℝ → ℝ) (z : Z),
      p z ∈ K → 0 < p z ^ 2 + L^2 → b (u z) ∈ Icc 0 1 →
      SpinBound C L g G b z := by
  let cost := fun x : ℝ × ℝ => max
    (3 + 2*(x.2 * hyperH L x.1 ^ 2 * deriv g x.1)^2)
    (2 * (|hyperH L x.1 ^ 2 * deriv g x.1| + |G x.1|))
  have hc : Continuous cost := by
    have := hg.continuous_deriv (by simp)
    have hGc := hG.continuous
    unfold cost hyperH
    fun_prop
  obtain ⟨B, hB⟩ := (hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).bddAbove_image hc.continuousOn
  refine ⟨max B 1, le_max_right _ _, fun b z hp hz hb => ?_⟩
  have h : cost (p z, b (u z)) ≤ max B 1 :=
    le_trans (hB ⟨_, ⟨hp, hb⟩, rfl⟩) (le_max_left _ _)
  exact bound_at (H_ne hz) (max_le_iff.mp h).1 (max_le_iff.mp h).2

end

end Coframe

/-! ## Results -/

section

variable {L : ℝ} {g G b : ℝ → ℝ} {z : Cyl × Cyl}

public theorem rotate_smooth (hg : ContDiff ℝ ∞ g) :
    Smooth ⊤ (rotate g) :=
  Coframe.smooth_rotate hg

/-- Area equals that of the untwisted line. -/
public theorem spin_area :
    (spin L g G b z).area =
      (hyper L z.1.1).area.pull (ContinuousLinearMap.fst ℝ _ _) :=
  Coframe.area

/-- Unrotated endpoint. -/
public theorem spin_zero
    (h : (b z.2.1 = 0 ∧ deriv b z.2.1 = 0) ∨
      (deriv g z.1.1 = 0 ∧ G z.1.1 = 0)) :
    spin L g G b z =
      (hyper L z.1.1).pull (ContinuousLinearMap.fst ℝ _ _) :=
  Coframe.endpoint_zero h

/-- Fully rotated endpoint. -/
public theorem spin_one
    (hg : ContDiff ℝ ∞ g)
    (hb : b z.2.1 = 1)
    (hd : deriv b z.2.1 = 0) :
    spin L g G b z =
      (hyper L z.1.1).pull (diff (rotate g ∘ Prod.fst) z) :=
  Coframe.endpoint_one hg hb hd

/-- Differential identities (connection p dt + d(bG)). -/
public theorem spin_regular {P : Type} [TopologicalSpace P] [Space P]
    (hg : ContDiff ℝ ∞ g)
    (hG : ContDiff ℝ ∞ G)
    (hd : ∀ p, deriv G p = p * deriv g p)
    (hb : ContDiff ℝ ∞ b)
    (hz : 0 < z.1.1^2 + L^2) (a : P) :
    SurfaceCalibration.RegularAt (fun _ : P => spin L g G b) a z :=
  Coframe.regular hg hG hd hb hz a

/-- Uniform metric comparison and torsion bound by cutoff derivative. -/
public theorem spin_bound (L : ℝ)
    (hg : ContDiff ℝ ∞ g)
    (hG : ContDiff ℝ ∞ G)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ C ≥ 1, ∀ (b : ℝ → ℝ) (z : Cyl × Cyl),
      z.1.1 ∈ K → 0 < z.1.1^2 + L^2 → b z.2.1 ∈ Icc 0 1 →
      SpinBound C L g G b z :=
  Coframe.bound L hg hG K hK

end

end Yamabe.Surgery.ProductGeometry.DehnTwist

end OAI
