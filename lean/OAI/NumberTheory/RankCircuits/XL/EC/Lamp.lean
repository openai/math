module

public import OAI.NumberTheory.RankCircuits.XL.EC.Rudder
public import OAI.NumberTheory.RankCircuits.XL.EC.Lantern
public import OAI.NumberTheory.RankCircuits.XL.EC.Garnet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

variable {F : Type} [Field F] [CharZero F]

namespace Rudder

lemma downwind {D : WeierstrassCurve F} [D.IsShortNF] [D.IsElliptic]
    (tj : Transcendental ℚ D.j) (f : Full D) :
    ∃ t u : F, Transcendental ℚ t ∧ Transcendental ℚ u ∧ IsSquare (E t) ∧
      t^2*u^2-t*(u^3-4*u^2-4*u+1)+13*u = 0 := by
  obtain ⟨t,j,s⟩ := level f
  have n : t ≠ 0 := by intro k; rw [k] at j; norm_num [H,L] at j
  have tt : Transcendental ℚ t := by
    intro alg; apply tj; rw [(eq_div_iff n).mpr j]; unfold H L; prism_alg
  obtain ⟨x,e⟩ := f.cubic tj t (H t) (L t) (E t) (G t) n j
    (by rw [sub_mul,j,split,add_sub_cancel_right])
  let z := (x-t^2-3*t-5)/6
  rw [show x = t^2+3*t+5+6*z by dsimp [z]; ring] at e
  unfold E H L G at e
  have dn : (t+1)*z+1 ≠ 0 := by kron_ideal [e,n]
  let u := 4+t+4*z/((t+1)*z+1)
  have rel : t^2*u^2-t*(u^3-4*u^2-4*u+1)+13*u = 0 := by
    unfold u
    set d := (t+1)*z+1
    field_simp
    unfold d
    kron_ideal [e]
  refine ⟨t,u,tt,?_,s,rel⟩
  intro alg
  have r := refract% tt rel
  kron_ideal [r 0,r 1]

lemma mirage (d : F) (hd : d^2 = 13)
    {D : WeierstrassCurve F} [D.IsShortNF] [D.IsElliptic]
    (tj : Transcendental ℚ D.j) (f : Full D) :
    ∃ v y : F, Transcendental ℚ v ∧
      y^2 = (-6+2*d)*v^3+(-5+3*d)/2*v^2+(-1+d)*v+1 := by
  obtain ⟨t,u,tt,tu,⟨s,e⟩,r⟩ := downwind tj f
  unfold E at e
  have sn : s ≠ 0 := by
    intro n; rw [n] at e; kron_ideal [refract% tt e 0]
  have un : u-1 ≠ 0 := by intro n; kron_ideal [refract% tu n 0]
  let g := 2*u+3+d
  have gn : g ≠ 0 := by
    intro n
    have p : (2*u+3)^2 = 13 := by unfold g at n; kron_ideal [n,hd]
    kron_ideal [refract% tu p 0]
  let v := 1/(u-1)
  refine ⟨v,2*(u^2*(t^2+6*t+13)+d*(u-1)*(u^2+1))/(s*g*(u-1)^2),?_,?_⟩
  · intro alg
    have p : v*(u-1) = 1 := div_mul_cancel₀ _ un
    kron_ideal [refract% tu p 1]
  · unfold v
    field_simp
    rw [sq s,← e]
    unfold g
    kron_ideal [r,hd]

lemma period (l : Lights F) :
    ∃ d : F, d^2 = 13 ∧ IsSquare (-39-9*d) := by
  obtain ⟨z,k⟩ := l 13 (by decide)
  let p := z+z^3+z^9
  let q := z^12+z^10+z^4
  let d := -1-2*(p+q)
  have hd : d^2 = 13 := by
    dsimp [d,p,q]
    kron_ideal [k.pow_eq_one,k.ne_one (by decide)]
  have e : -39-9*d = 6*(p-q)^2 := by
    dsimp [d,p,q]
    kron_ideal [k.pow_eq_one,k.ne_one (by decide)]
  refine ⟨d,hd,?_⟩
  rw [e]
  have g : IsSquare (6 : F) := by simpa using l.on 6
  exact g.mul ⟨_,sq _⟩

lemma beam (l : Lights F) {D : WeierstrassCurve F} [D.IsShortNF] [D.IsElliptic]
    (tj : Transcendental ℚ D.j) (f : Full D) :
    Glow (1716:F) (-83824) := by
  obtain ⟨d,hd,s⟩ := period l
  have alg : IsAlgebraic ℚ d := by
    by_contra k
    have td : Transcendental ℚ d := k
    kron_ideal [refract% td hd 0]
  have half : Glow (121/6-11*d/2) (4030/27-124*d/3) := by
    obtain ⟨v,y,tv,e⟩ := mirage d hd tj f
    let x := (-6+2*d)*v+(-5+3*d)/6
    refine ⟨x,(-6+2*d)*y,?_,?_⟩
    · intro algx
      have h : 6*x+5-3*d = (-36+12*d)*v := by dsimp [x]; ring
      have r := refract% tv h
      kron_ideal [r 0,r 1,hd]
    · dsimp [x]
      rw [mul_pow,e]
      field_simp
      kron_eq [hd]
  exact half.scale (by kron_ideal [hd]) (by prism_alg) s
    (by field_simp; kron_eq [hd]) (by field_simp; kron_eq [hd])

end Rudder

namespace Garnet

lemma via5 (g : Glow (1716:F) (-83824)) : Glow (-185484:F) 31260944 := by
  apply g.pipe
    (fun x => x^2+52*x-1196)
    (fun x => 37440*x^3-584064*x^2-8176896*x-1346462208)
    (fun x => -37440*x^4+3115008*x^3-109804032*x^2+7208128512*x+149811637248)
  · intro x t e; kron_ideal [refract% t e 0]
  · intro x t z e alg
    have r := refract% t e
    kron_ideal [r 0,r 1]
  · intro x; kron_eq


lemma light {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]
    (h : Garnet E.j) : Beacon E := by
  intro K _ _ l D _ _ t f
  have g := Rudder.beam l t f
  rcases h with j|j
  · apply glow_spill l 1716 (-83824) (by norm_num) (by norm_num) (by rw [j]; norm_num)
    push_cast
    exact g
  · apply glow_spill l (-185484) 31260944 (by norm_num) (by norm_num) (by rw [j]; norm_num)
    push_cast
    exact via5 g
