module

public import OAI.NumberTheory.RankCircuits.XL.Auto.QGroup
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Action on projective line
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open scoped OnePoint

/-- Rational projective line. -/
abbrev P := OnePoint ℚ


section

variable {K : Type*} [Field K]

open scoped Classical in
/-- Homogeneous coordinates (dummy ∞ if both vanish). -/
def ratio (a c : K) : OnePoint K :=
  if c = 0 then ∞ else ↑(a/c)

lemma ratio_eq [DecidableEq K] (a c : K) :
    ratio a c = if c = 0 then ∞ else ↑(a/c) := by
  by_cases h : c = 0 <;> simp [ratio,h]

@[simp] lemma ratio_zero (a : K) : ratio a 0 = ∞ := by simp [ratio]

lemma ratio_ne_zero (a : K) {c : K} (h : c ≠ 0) : ratio a c = ↑(a/c) := by
  simp [ratio,h]

@[simp] lemma ratio_one (a : K) : ratio a 1 = ↑a := by simp [ratio]

@[simp] lemma ratio_eq_infty (a c : K) : ratio a c = ∞ ↔ c = 0 := by
  by_cases h : c = 0 <;> simp [ratio,h]

lemma ratio_mul (a c : K) {t : K} (h : t ≠ 0) :
    ratio (a * t) (c * t) = ratio a c := by
  rcases eq_or_ne c 0 with rfl|hc
  · simp
  rw [ratio_ne_zero _ (mul_ne_zero hc h), ratio_ne_zero _ hc, mul_div_mul_right _ _ h]

namespace GL2

open scoped Classical in
instance lineAction : MulAction (GL2 K) (OnePoint K) :=
  curtain (MulAction.compHom _ toGL.toMonoidHom)

variable (g : GL2 K)

lemma smul_infty : g • (∞ : OnePoint K) = ratio g.a g.c := by
  classical
  rw [ratio_eq, lineAction, curtain_eq]
  exact OnePoint.smul_infty_eq_ite (toGL g)

lemma smul_coe (x : K) :
    g • (x : OnePoint K) = ratio (g.a * x + g.b) (g.c * x + g.d) := by
  classical
  rw [ratio_eq, lineAction, curtain_eq]
  exact OnePoint.smul_some_eq_ite (g := toGL g)

lemma toGL_smul [DecidableEq K] (x : OnePoint K) : toGL g • x = g • x := by
  cases x
  · rw [OnePoint.smul_infty_eq_ite, smul_infty, ratio_eq]; rfl
  · rw [OnePoint.smul_some_eq_ite, smul_coe, ratio_eq]; rfl

lemma smul_ratio (x y : K) (h : x ≠ 0 ∨ y ≠ 0) :
    g • ratio x y = ratio (g.a * x + g.b * y) (g.c * x + g.d * y) := by
  rcases eq_or_ne y 0 with rfl|hy
  · have hx : x ≠ 0 := h.resolve_right (not_not.mpr rfl)
    simp [smul_infty, ratio_mul _ _ hx]
  rw [ratio_ne_zero _ hy, smul_coe, ← ratio_mul _ _ hy]
  simp [add_mul, mul_assoc, hy]

@[simp] lemma scalar_smul (u : Kˣ) (x : OnePoint K) : scalar u • x = x := by
  cases x <;> simp [smul_infty, smul_coe, ratio]

lemma map_smul_line {L : Type*} [Field L] (f : K →+* L) (x : OnePoint K) :
    OnePoint.map f (g • x) = map f g • OnePoint.map f x := by
  classical
  rw [← toGL_smul, OnePoint.map_smul, ← toGL_smul]
  have h : Matrix.GeneralLinearGroup.map f (toGL g) = toGL (map f g) := by
    apply Units.ext
    exact (mat_map g f).symm
  rw [h]

end GL2

end

namespace QG

instance : MulAction QG P := MulAction.compHom _ toGL2

variable (g : QG)

lemma smul_def (x : P) : g • x = g.m • x := rfl

lemma smul_infty : g • (∞ : P) = ratio g.m.a g.m.c := GL2.smul_infty _

@[simp] lemma smul_infty_eq : g • (∞ : P) = ∞ ↔ g.m.c = 0 := by
  rw [smul_infty, ratio_eq_infty]

lemma smul_coe (x : ℚ) :
    g • (x : P) = ratio (g.m.a * x + g.m.b) (g.m.c * x + g.m.d) :=
  GL2.smul_coe _ _

lemma smul_zero :
    g • ((0 : ℚ) : P) = ratio g.m.b g.m.d := by simp [smul_coe]

lemma smul_ratio (x y : ℚ) (h : x ≠ 0 ∨ y ≠ 0) :
    g • ratio x y = ratio (g.m.a * x + g.m.b * y) (g.m.c * x + g.m.d * y) :=
  GL2.smul_ratio _ _ _ h

@[simp] lemma scalar_smul (u : ℚˣ) (x : P) : scalar u • x = x := GL2.scalar_smul _ _

end QG

open scoped Matrix

lemma exists_SG_col (a c : ℤ) (h : IsCoprime a c) :
    ∃ γ : SG, γ 0 0 = a ∧ γ 1 0 = c := by
  obtain ⟨d,b,h⟩ := h
  exact ⟨⟨!![a, -b; c, d], by rw [Matrix.det_fin_two_of]; linear_combination h⟩,
    rfl, rfl⟩

lemma exists_sgQ_infty (x : P) : ∃ γ : SG, sgQ γ • (∞ : P) = x := by
  cases x using OnePoint.rec with
  | infty => exact ⟨1, by simp⟩
  | coe x =>
    obtain ⟨γ,h,k⟩ := exists_SG_col _ _ x.isCoprime_num_den
    use γ
    rw [QG.smul_infty, sgQ_m, sg_a, sg_c, h, k, Int.cast_natCast,
      ratio_ne_zero _ (by exact_mod_cast x.den_nz), Rat.num_div_den]

end OAI.NumberTheory.RankCircuits.XL.Auto
