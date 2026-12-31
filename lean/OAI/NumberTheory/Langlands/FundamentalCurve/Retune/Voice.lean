module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Local
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Realize

/-! Interface for forms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

open scoped ComplexConjugate

def twist : Bool → ℂ → ℂ
  | false, z => z
  | true, z => conj z

variable [Points k] [Points l]

@[ext]
structure Voice (e : Retag k l) (neg : Bool) where
  omega {R} (d : Deco (e.al R)) : (e.deco d).O ≃ₗ[ℝ] d.O
  natural {R S d d'} {f : R ⟶ S} (h : (e.deco d).Hom (e.deco d') f) (x) :
    omega d' (h.omap x) = (e.deco_hom.mp h).omap (omega d x)
  i {R} (d : Deco (e.al R)) (x) :
    omega d (Complex.I • x) = sign neg (Complex.I • omega d x)
  reals {R} (d : Deco (e.al R)) (a : Reals R) (x) :
    omega d ((e.deco d).act (toComplex a) x) = d.act (toComplex a) (omega d x)
  small {R} (d : Deco (e.al R)) (x) :
    (e.deco d).Small x ↔ d.Small (fun n => omega d (x n))

variable {e : Retag k l} {neg : Bool}

def Tune.Transports (t : Tune e neg) (v : Voice e neg) : Prop :=
  ∀ ⦃R⦄ (d : Deco (e.al R)) (x : Symbol (e.deco d)) (y : Symbol d),
    (∀ n, t.pi R (x n) = y n) → v.omega d (Symbol.realize x) = Symbol.realize y

namespace Voice
variable {R} (v : Voice e neg) (d : Deco (e.al R))

lemma smul (z x) : v.omega d (z • x) = twist neg z • v.omega d x := by
  rw [← Complex.re_add_im z]
  cases neg <;> simp [-Complex.re_add_im, add_smul, mul_smul, v.i, twist, sign]

lemma act {a : Complexes R} {b : Complexes (e.al R)}
    (h : ∀ p, b p = twist neg (a p)) (x) :
    v.omega d ((e.deco d).act a x) = d.act b (v.omega d x) := by
  let c : Reals R := ⟨_, Complex.continuous_re.comp a.continuous⟩
  let s : Reals R := ⟨_, Complex.continuous_im.comp a.continuous⟩
  have ea : a = toComplex c + Complex.I • toComplex s := by
    ext p : 1
    change a p = ((a p).re : ℂ) + Complex.I * (a p).im
    rw [mul_comm,Complex.re_add_im]
  have eb : b = toComplex c + twist neg Complex.I • toComplex s := by
    ext p : 1
    rw [h, ea]
    change twist neg ((c p : ℂ) + Complex.I * s p) = (c p : ℂ) + twist neg Complex.I * s p
    cases neg <;> simp [twist]
  rw [ea, eb, map_add, map_smul, map_add, map_smul,
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    map_add, v.smul, v.reals, v.reals]

end Voice

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
