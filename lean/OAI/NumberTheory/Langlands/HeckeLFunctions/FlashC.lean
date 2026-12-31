module

public import OAI.NumberTheory.Langlands.Blink
public import OAI.NumberTheory.Langlands.Hyper.TrialC
public import OAI.NumberTheory.Langlands.QuatStr.Sigma

/-!
# Complexifying a flash
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open LinearAlgebra.Langlands

open CategoryTheory Hyper

namespace Flash

open Analysis.Langlands

variable (F G : Flash ℝ)

/-- Complexification in each component. -/
abbrev complex : Flash ℂ where
  V := Complexif F.V
  M := Complexif F.M
  W := Complexif F.W
  p := Complexif.map F.p
  μ :=
    { toFun := fun x =>
        { toFun := fun y =>
            ⟨F.μ x.re y.re - F.μ x.im y.im, F.μ x.re y.im + F.μ x.im y.re⟩
          map_add' := by intros; ext <;> simp <;> abel
          map_smul' := by intros; ext <;> simp [smul_sub] <;> abel }
      map_add' := by intros; ext <;> simp <;> abel
      map_smul' := by intros; ext <;> simp [smul_sub] <;> abel }
  skew x y := by
    ext <;> simp
    · rw [F.skew x.re,F.skew x.im]; abel
    · rw [F.skew x.re,F.skew x.im]

lemma mul_re (x y) :
    (F.complex.μ x y).re = F.μ x.re y.re - F.μ x.im y.im := rfl

lemma mul_im (x y) :
    (F.complex.μ x y).im = F.μ x.re y.im + F.μ x.im y.re := rfl


def re (x : F.complex.R) : F.R :=
  ((F.complex.a x).re,(F.complex.b x).re,(F.complex.c x).re,(F.complex.d x).re)

def im (x : F.complex.R) : F.R :=
  ((F.complex.a x).im,(F.complex.b x).im,(F.complex.c x).im,(F.complex.d x).im)

lemma both {x y} (hr : F.re x = F.re y) (hi : F.im x = F.im y) : x = y :=
  F.complex.ext
    (Complex.ext (congrArg F.a hr) (congrArg F.a hi))
    (Complexif.ext (congrArg F.b hr) (congrArg F.b hi))
    (Complexif.ext (congrArg F.c hr) (congrArg F.c hi))
    (Complexif.ext (congrArg F.d hr) (congrArg F.d hi))

variable {F G}

/-- Complexified map. -/
abbrev Hom.complex (f : F.Hom G) : F.complex.Hom G.complex where
  v := Complexif.map f.v
  w := Complexif.map f.w
  m := Complexif.map f.m
  comm _ := Complexif.ext (f.comm _) (f.comm _)
  mul x y := by ext <;> simp [f.mul]

lemma Hom.re (f : F.Hom G) (x) : G.re (f.complex.map x) = f.map (F.re x) := rfl
lemma Hom.im (f : F.Hom G) (x) : G.im (f.complex.map x) = f.map (F.im x) := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "r" => (Real.sqrt 2)⁻¹

/-- Apply a map on real vectors to the positive eigenspace vectors
`(x - i I x)/√2`. -/
def positive (v : E →ₗ[ℝ] F.V) : E →ₗ[ℂ] F.complex.V :=
  let g : E →ₗ[ℝ] Complexif F.V :=
    { toFun := fun x => ⟨v x, -v (Complex.I • x)⟩
      map_add' := by intros; ext <;> simp [add_comm]
      map_smul' := by intros; ext <;> simp [smul_comm Complex.I] }
  r • show E →ₗ[ℂ] Complexif F.V from
    { toFun := g
      map_add' := map_add _
      map_smul' := by
        have h (x) : g (Complex.I • x) = Complex.I • g x := by ext <;> simp [g,smul_smul]
        intro z x
        rw [← Complex.re_add_im z]
        simp only [RingHom.id_apply,add_smul,mul_smul,Complex.coe_smul,map_add,map_smul,h] }

lemma positive_re (v : E →ₗ[ℝ] F.V) (x) : (positive v x).re = r • v x :=
  Complexif.real_smul_re _ _

lemma positive_im (v : E →ₗ[ℝ] F.V) (x) :
    (positive v x).im = r • -v (Complex.I • x) :=
  Complexif.real_smul_im _ _

/-- Compatibility with sigma's normalization in positive eigenspace coordinates. -/
lemma positive_prod (v : E →ₗ[ℝ] F.V) (Q : QuatStr E) (w : PSquare ℝ E →ₗ[ℝ] F.W)
    (h : ∀ x y, F.μ (v x) (v y) = (2 : ℝ)⁻¹ •
      w (PSquare.mul ℝ (Q.J x) y - PSquare.mul ℝ x (Q.J y))) (x y) :
    F.complex.μ (positive v x) (positive v y) = Complexif.map w (Q.sigma x y) := by
  have hr (y) :
      (F.complex.μ (positive v x) (positive v y)).re = (Complexif.map w (Q.sigma x y)).re := by
    have e : r * r = (2 : ℝ)⁻¹ := by rw [← pow_two,inv_pow, Real.sq_sqrt (by norm_num)]
    rw [mul_re, positive_re, positive_re, positive_im, positive_im, Complexif.map_re]
    simp only [map_smul,LinearMap.smul_apply,smul_neg,smul_smul,e,map_neg,
      LinearMap.neg_apply,neg_neg]
    rw [h,h,Q.J_I,Q.J_I,Q.sigma_re,Q.avg_apply,Q4.sum]
    simp only [Q.act_one,Q.act_i,Q.act_j,Q.act_k,Q.sq,smul_neg,map_neg,neg_apply,map_sub,
      map_add,map_smul]
    module
  refine Complexif.ext (hr y) ?_
  have hr' := hr (Complex.I • y)
  rw [map_smul,map_smul,map_smul,map_smul,Complexif.smul_re,Complexif.smul_re] at hr'
  simpa only [Complex.I_re,Complex.I_im,zero_smul,one_smul,zero_sub,neg_inj] using hr'

lemma positive_vanishing (v : E →ₗ[ℝ] F.V) {x} (h : positive v x = 0) : v x = 0 :=
  (smul_eq_zero.mp (show r • v x = 0 by rw [← positive_re,h]; rfl)).resolve_left
    (by positivity)

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

lemma positive_natural (f : F.Hom G) (v : E →ₗ[ℝ] F.V) (v' : D →ₗ[ℝ] G.V)
    (g : E →ₗ[ℂ] D) (h : ∀ x, f.v (v x) = v' (g x)) (x) :
    f.complex.v (positive v x) = positive v' (g x) := by
  apply Complexif.ext
  · change f.v (positive v x).re = _
    rw [positive_re,positive_re,map_smul,h]
  · change f.v (positive v x).im = _
    rw [positive_im,positive_im,map_smul,map_neg,h,map_smul]

end Flash

namespace Blink
variable {C : Type 1} [SmallCategory C] (B : Blink ℝ C)

abbrev complex : Blink ℂ C where
  fiber X := (B.fiber X).complex
  res u := (B.res u).complex
  id X x := Flash.both _ (B.id X ((B.fiber X).re x)) (B.id X ((B.fiber X).im x))
  comp {_ _ Z} u v x := Flash.both _ (B.comp u v ((B.fiber Z).re x)) (B.comp u v ((B.fiber Z).im x))

variable {B} {A : Sys ℝ C}

/-- Complexification of entry. -/
abbrev Entry.complex (E : B.Entry A) : B.complex.Entry A.complex where
  m X := Complexif.map (E.m X)
  natural u _ := Complexif.ext (E.natural u _) (E.natural u _)
  zero X _ := Complexif.ext (E.zero X _) (E.zero X _)
  inj X _ _ e := Complexif.ext (E.inj X (congrArg Complexif.re e))
    (E.inj X (congrArg Complexif.im e))
  range X y hy := by
    obtain ⟨x,hx⟩ := E.range X y.re (congrArg Complexif.re hy)
    obtain ⟨z,hz⟩ := E.range X y.im (congrArg Complexif.im hy)
    exact ⟨⟨x,z⟩,Complexif.ext hx hz⟩

end Blink
end OAI.NumberTheory.Langlands.HeckeLFunctions
