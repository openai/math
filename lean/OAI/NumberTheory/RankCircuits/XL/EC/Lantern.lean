module

public import OAI.NumberTheory.RankCircuits.XL.EC.Glow
public import OAI.NumberTheory.RankCircuits.XL.EC.Sextant
public import OAI.NumberTheory.RankCircuits.XL.EC.Jasper

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef
variable {F : Type} [Field F] [CharZero F]

lemma Glow.pipe {a b A B : F} (g : Glow a b) (q h k : F → F)
    (n : ∀ x, Transcendental ℚ x → q x ≠ 0)
    (s : ∀ x, Transcendental ℚ x → ∀ z : F,
      (z-x)*(q x)^2 = h x → Transcendental ℚ z)
    (e : ∀ x,
      (x^3+a*x+b)*((q x)^3+k x)^2 =
      (x*(q x)^2+h x)^3+A*(x*(q x)^2+h x)*(q x)^4+B*(q x)^6) :
    Glow A B := by
  obtain ⟨x,y,t,p⟩ := g
  refine ⟨x+h x/(q x)^2,y*(1+k x/(q x)^3),?_,?_⟩
  · apply s x t
    rw [add_sub_cancel_left,div_mul_cancel₀ _ (pow_ne_zero _ (n x t))]
  · rw [mul_pow,p]
    field_simp [n x t]
    linear_combination e x

namespace Jasper

lemma via3 (g : Glow (3165:F) (-31070)) : Glow (-35235:F) 3069090 := by
  apply g.pipe (fun x => x+15) (fun x => 7680*x-212480) (fun x => 540160-7680*x)
  · intro x t e; kron_ideal [refract% t e 0]
  · intro x t z e alg
    have r := refract% t e
    kron_ideal [r 0,r 1]
  · intro x; kron_eq

lemma via5 (g : Glow (3165:F) (-31070)) : Glow (-451875:F) (-116918750) := by
  apply g.pipe
    (fun x => x^2-130*x+1921)
    (fun x => 91008*x^3-6963840*x^2+210950784*x-1001520000)
    (fun x => -91008*x^4+2096640*x^3-108373248*x^2+4674608640*x+144841256064)
  · intro x t e; kron_ideal [refract% t e 0]
  · intro x t z e alg
    have r := refract% t e
    kron_ideal [r 0,r 1]
  · intro x; kron_eq

lemma final3 (g : Glow (-451875:F) (-116918750)) :
    Glow (-151875:F) (-268818750) := by
  apply g.pipe (fun x => x+375) (fun x => -60000*x-23300000)
    (fun x => 60000*x+24100000)
  · intro x t e; kron_ideal [refract% t e 0]
  · intro x t z e alg
    have r := refract% t e
    kron_ideal [r 0,r 1]
  · intro x; kron_eq

end Jasper

variable {D : WeierstrassCurve F} [D.IsShortNF] [D.IsElliptic] [Geometry]

lemma flare (l : Lights F) (t : Transcendental ℚ D.j) (f : Full D) :
    ∃ z : F, Transcendental ℚ z ∧ D.j = z^3*(z^2+5*z+40) := by
  obtain ⟨z,j⟩ := Star.quintic f l
  exact ⟨z,fun alg => t (by rw [j]; prism_alg),j⟩

lemma shellGlow (l : Lights F) (t : Transcendental ℚ D.j) (f : Full D) :
    Glow (0:F) (-135/4) := by
  obtain ⟨z,tz,j⟩ := flare l t f
  obtain ⟨g,e⟩ := f.cube
  let x := g/z
  have n : z ≠ 0 := fun h => tz (by rw [h]; prism_alg)
  have h : x^3 = z^2+5*z+40 := by
    rw [show x = _ from rfl,div_pow,e,j,mul_div_cancel_left₀ _ (pow_ne_zero _ n)]
  refine ⟨x,z+5/2,?_,by rw [h]; ring⟩
  intro alg
  have r := refract% tz h
  kron_ideal [r 0,r 1]

namespace Jasper

lemma shine (l : Lights F) (t : Transcendental ℚ D.j) (f : Full D) :
    ∃ w y : F, Transcendental ℚ w ∧ y^2 = w*(4*w^3+28*w^2+17*w+16) := by
  obtain ⟨z,tz,j⟩ := flare l t f
  obtain ⟨x,e⟩ := f.cubic t 1 (z^2+5*z+40) z (z-3) (z^2+4*z+24)
    one_ne_zero (by rw [j]; ring) (by rw [j]; kron_eq)
  let w := (x-z-4)/6
  have h : x = z+4+6*w := by dsimp [w]; ring
  rw [h] at e
  refine ⟨w,2*w*z+(2*w^2+w-8),?_,?_⟩
  · intro alg
    have r := refract% tz e
    kron_ideal [r 0,r 1,r 2]
  · kron_ideal [e]

lemma beam (l : Lights F) (t : Transcendental ℚ D.j) (f : Full D) :
    Glow (3165:F) (-31070) := by
  obtain ⟨w,y,tw,e⟩ := shine l t f
  obtain ⟨r,k⟩ := l.sqrt 3
  rw [Rat.cast_ofNat] at k
  let x := 48/w+17
  have n : w ≠ 0 := fun h => tw (by rw [h]; prism_alg)
  refine ⟨x,48*r*(y/w^2),?_,?_⟩
  · intro alg
    have h : (x-17)*w = 48 := by rw [show x = _ from rfl,add_sub_cancel_right,div_mul_cancel₀ _ n]
    kron_ideal [refract% tw h 0]
  · dsimp [x]
    rw [mul_pow,mul_pow,k,div_pow,e]
    field_simp
    kron_eq

lemma light {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]
    (h : Jasper E.j) : Beacon E := by
  intro K _ _ l D _ _ t f
  have g := beam l t f
  rcases h with j|j|j|j
  · apply glow_spill l (-35235) 3069090 (by norm_num) (by norm_num) (by rw [j]; norm_num)
    push_cast
    exact via3 g
  · apply glow_spill l 3165 (-31070) (by norm_num) (by norm_num) (by rw [j]; norm_num)
    push_cast
    exact g
  · apply glow_spill l (-451875) (-116918750) (by norm_num) (by norm_num) (by rw [j]; norm_num)
    push_cast
    exact via5 g
  · apply glow_spill l (-151875) (-268818750) (by norm_num) (by norm_num) (by rw [j]; norm_num)
    push_cast
    exact final3 (via5 g)

end Jasper

lemma shellLight {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]
    (a : E.a₄ = 0) (r : ℚ) (b : E.a₆ = r^3*(-135/4)) : Beacon E := by
  have n : r ≠ 0 := by kron_field [short_nd E,a,b]
  intro K _ _ l D _ _ t f
  apply Glow.spill
  apply (shellGlow l t f).scale (Rat.cast_ne_zero.mpr n) (by prism_alg) (l.on r)
  · simp [a]
  · rw [b]; push_cast; rfl
