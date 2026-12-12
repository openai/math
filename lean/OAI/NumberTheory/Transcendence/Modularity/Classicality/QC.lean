module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packet
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Multiplier
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Regular
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Spec


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane Classicality

namespace QC

/-- The `i`-th twisted derivative. -/
def theta (k i : ℕ) : A.twisted k i →ₗ[ℂ] (GLAd → ℍ → ℂ) :=
  LinearMap.pi fun g => GLAd.detNegPow i g • ((diffOp ^ i).comp (A.ev k g))

variable {k i : ℕ}

theorem theta_apply (v : A.twisted k i) (g : GLAd) :
    theta k i v g = GLAd.detNegPow i g • (diffOp ^ i) (v.val g) := rfl

theorem theta_ρ (v : A.twisted k i) (g : GLAd) :
    theta k i ((A.twisted k i).ρ g v) = fun x => theta k i v (x*g) := by
  funext x
  rw [A.twisted_ρ, LinearMap.smul_apply, map_smul, Pi.smul_apply, theta_apply, theta_apply,
    A.val_ρ, map_mul, mul_smul, smul_comm]

end QC

def QC (w : ℕ) : Submodule ℂ (GLAd → ℍ → ℂ) :=
  Submodule.span ℂ {f | ∃ (m i : ℕ), m+2 + 2*i = w ∧ f ∈ Set.range (QC.theta (m+2) i)}

namespace QC

variable {w m i : ℕ} {f : GLAd → ℍ → ℂ}

theorem theta_mem (hw : m+2 + 2*i = w) (v : A.twisted (m+2) i) :
    theta (m+2) i v ∈ QC w :=
  Submodule.subset_span ⟨m, i, hw, v, rfl⟩

@[elab_as_elim] theorem induction {motive : ∀ f, f ∈ QC w → Prop} (hf : f ∈ QC w)
    (theta : ∀ m i (hw : m+2 + 2*i = w) v, motive _ (theta_mem hw v))
    (zero : motive 0 ((QC w).zero_mem))
    (add : ∀ x y hx hy, motive x hx → motive y hy → motive (x+y) ((QC w).add_mem hx hy))
    (smul : ∀ (c : ℂ) x hx, motive x hx → motive (c • x) ((QC w).smul_mem _ hx)) :
    motive f hf :=
  Submodule.span_induction (by rintro _ ⟨_,_,hw,v,rfl⟩; exact theta _ _ hw v)
    zero add smul hf

theorem translate (hf : f ∈ QC w) (g : GLAd) :
    (fun x => f (x*g)) ∈ QC w := by
  induction hf using induction with
  | theta m i hw v => rw [← theta_ρ]; exact theta_mem hw _
  | zero => exact (QC w).zero_mem
  | add _ _ _ _ hx hy => exact (QC w).add_mem hx hy
  | smul _ _ _ hx => exact (QC w).smul_mem _ hx

def action (w : ℕ) : Representation ℂ GLAd (QC w) where
  toFun g := (LinearMap.funLeft _ _ (· * g)).restrict (fun _ hf => translate hf g)
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => congrArg f.val (mul_one x))
  map_mul' g h := LinearMap.ext fun f =>
    Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g h).symm)

abbrev rep (w : ℕ) : Rep ℂ GLAd := .of (action w)

theorem val_ρ (g : GLAd) (f : rep w) (x : GLAd) :
    ((rep w).ρ g f).val x = f.val (x*g) := rfl

def thetaAd (m i : ℕ) {w : ℕ} (hw : m+2 + 2*i = w) :
    (A.twisted (m+2) i).Hom' (rep w) where
  toLinearMap := (theta (m+2) i).codRestrict (QC w) (theta_mem hw)
  isIntertwining' g := LinearMap.ext fun v => Subtype.ext (theta_ρ v g)

theorem val_thetaAd (hw : m+2 + 2*i = w) (v : A.twisted (m+2) i) :
    (thetaAd m i hw v).val = theta (m+2) i v := rfl

theorem regular (hf : f ∈ QC w) (g : GLAd) : Regular (f g) := by
  induction hf using induction with
  | theta m i _ v =>
    rw [theta_apply]
    exact ((regular_global ((A.form v).isGlobal _)).diffOp_pow i).smul _
  | zero => exact Regular.zero
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul _ _ _ hx => exact hx.smul _

theorem Q_theta {k : ℕ} (v : A.twisted k i) (g : GLAd) (r : ℚ) :
    Q r (theta k i v g) =
      GLAd.detNegPow i g * ((r:ℂ)^i * Q r (v.val g)) := by
  rw [theta_apply, map_smul, smul_eq_mul,
    (regular_global ((A.form v).isGlobal _)).Q_diffOp_pow]

theorem Q_nonpos (hf : f ∈ QC w) (g : GLAd) {r : ℚ} (hr : r ≤ 0) :
    Q r (f g) = 0 := by
  rcases hr.lt_or_eq with h | rfl
  · exact (regular hf g).Q_neg h
  induction hf using induction with
  | theta m i _ v =>
    rw [Q_theta, Q_zero_global ((A.form v).isGlobal _), mul_zero, mul_zero]
  | zero => exact map_zero _
  | add _ _ _ _ hx hy => rw [Pi.add_apply, map_add, hx, hy, add_zero]
  | smul _ _ _ hx => rw [Pi.smul_apply, map_smul, hx, smul_zero]

theorem theta_injective (k i) : Function.Injective (theta k i) := by
  intro u v huv
  apply Subtype.ext
  funext g
  have hu := (A.form u).isGlobal g
  have hv := (A.form v).isGlobal g
  refine (regular_global hu).ext (regular_global hv) (fun r => ?_)
  by_cases hr : r = 0
  · rw [hr, Q_zero_global hu, Q_zero_global hv]
  replace huv := congrArg (Q r) (congrFun huv g)
  rw [Q_theta, Q_theta] at huv
  exact mul_left_cancel₀ (pow_ne_zero _ (Rat.cast_ne_zero.mpr hr))
    (mul_left_cancel₀ ((Group.isUnit g).map _).ne_zero huv)

end QC

namespace Entry

/-- Realization as quasimodular cusp forms (weight-indexed version). -/
def realizeAt (e : Entry) {w : ℕ} (hw : e.wt = w) : e.gl.Hom' (QC.rep w) :=
  (QC.thetaAd e.m e.i hw).comp e.incl

/-- Realization as quasimodular cusp forms. -/
def realize (e : Entry) : e.gl.Hom' (QC.rep e.wt) := e.realizeAt rfl

theorem realize_injective (e : Entry) : Function.Injective e.realize :=
  fun _ _ h => e.incl_injective (QC.theta_injective _ _ (congrArg Subtype.val h))

end Entry

namespace QC

class API : Prop where
  mul_mem {k j} {f h} : Multiplier j h → f ∈ QC k → h * f ∈ QC (k+j)
  span_realize (w : ℕ) :
    (⨆ (e : Entry) (hw : e.wt = w), LinearMap.range (e.realizeAt hw).toLinearMap) = ⊤
  Q_realize (e : Entry) (v : e.gl) (g : GLAd) (r : ℚ) (hr : 0 < r) :
    Q r ((e.realize v).val g) = r * A.W (e.m+2)
      (e.incl (e.gl.ρ (GLAd.a (Ifd.rat (Units.mk0 r hr.ne')) * g) v))
  smooth (w : ℕ) : (rep w).IsSmooth
  columns {w N W : ℕ} [NeZero N] (v : rep w)
    (hv : v ∈ (rep w).Fixed (GLAd.Kp N)) (hw : w ≤ W) :
    (fun x n : ℕ => (x:ℂ)^w * Q n (v.val 1)) ∈ columns N W

end QC

namespace Multiplier

variable [QC.API] {k j : ℕ} {h : GLAd → ℍ → ℂ}

/-- Multiplication on quasimodular cusp forms. -/
def multiply (hh : Multiplier j h) : QC.rep k →ₗ[ℂ] QC.rep (k+j) :=
  (LinearMap.mulLeft ℂ h).restrict (fun _ => QC.API.mul_mem hh)

theorem val_multiply (hh : Multiplier j h) (v : QC.rep k) :
    (hh.multiply v).val = h * v.val := rfl

theorem multiply_char (hh : Multiplier j h)
    (g : GLAd) (c : ℂ) (eq : ∀ x, h (x*g) = c • h x) (v : QC.rep k) :
    (QC.rep (k+j)).ρ g (hh.multiply v) =
      c • hh.multiply ((QC.rep k).ρ g v) := by
  apply Subtype.ext
  funext x
  change h (x*g) * v.val (x*g) = c • (h x * v.val (x*g))
  rw [eq, smul_mul_assoc]

end Multiplier

end OAI.NumberTheory.Transcendence.Modularity
