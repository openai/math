module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Clarina.Oval
public import OAI.NumberTheory.RankCircuits.LT.Theta.Clarina.Wind

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Filter Topology XL.Auto GL2
open scoped Real ComplexConjugate ComplexOrder
namespace Theta.Clarina

def tone (g : GL2 ℂ) (v : ℂ × ℂ) : ℂ :=
  e (Z g * v.1 * v.2) * G (size v / R g) / R g

@[fun_prop] lemma continuous_tone {X : Type} [TopologicalSpace X]
    {g : X → GL2 ℂ} {v : X → ℂ × ℂ} (hg : Continuous g) (hv : Continuous v) :
    Continuous fun x => tone (g x) (v x) := by
  refine Continuous.div (Continuous.mul (by fun_prop)
    (Complex.continuous_ofReal.comp (continuous_G.comp
      (Continuous.div (by fun_prop) (by fun_prop) (fun x => (R_pos _).ne')))))
      (by fun_prop) (fun x => R_ne _)

lemma tone_one (v : ℂ × ℂ) : 0 < tone 1 v := by
  simp [tone,Z,R,G_pos]

lemma tone_diagA (g : GL2 ℂ) (u : ℂˣ) (v : ℂ × ℂ) :
    tone (diagA u * g) v = tone g v := by rw [tone,tone,Z_diagA,R_diagA]

lemma tone_upper (g : GL2 ℂ) (u : ℂ) (v : ℂ × ℂ) :
    tone (upper u * g) v = e (u * (v.1 * v.2) / (det g : ℂ)) * tone g v := by
  rw [tone,tone,Z_upper,R_upper,add_mul,add_mul,e.map_add_eq_mul,
      show u / (det g : ℂ) * v.1 * v.2 = u * (v.1 * v.2) / (det g : ℂ) by ring]
  ring

lemma norm_tone (g : GL2 ℂ) (v : ℂ × ℂ) :
    ‖tone g v‖ = G (size v / R g) / R g := by
  simp [tone,norm_e,Real.norm_of_nonneg (G_pos _).le,Real.norm_of_nonneg (R_pos _).le]

lemma integrable_tone (g : GL2 ℂ) : Integrable (tone g) := by
  apply (integrable_norm_iff (by fun_prop)).mp
  simp_rw [norm_tone,size,add_div,G_add]
  exact ((oval_integrable (R_pos g)).mul_prod (oval_integrable (R_pos g))).div_const _

lemma tone_wave (g : GL2 ℂ) (x s : ℂ) :
    (∫ y, e (s*y) * tone g (x,y)) =
      (G (size (row (x / (det g : ℂ), s) g)) : ℂ) / 2 := by
  calc
    _ = (G (‖x‖^2 / R g) : ℂ) / R g *
        ∫ y : ℂ, e ((s + Z g * x)*y) * G (‖y‖^2 / R g) := by
      rw [← integral_const_mul]
      congr 1
      funext y
      rw [tone,size,add_div,G_add,Complex.ofReal_mul,add_mul,e.map_add_eq_mul]
      ring
    _ = _ := by
      rw [oval (R_pos _),size_row,G_add,Complex.ofReal_mul]
      have := R_ne g
      field_simp

private lemma full_wave (g : GL2 ℂ) (a b D : ℂ) :
    (∫ v : ℂ × ℂ, e (-(a*v.2 + b*v.1) / D) * tone g v) =
      ∫ x, e (-b*x / D) *
        ((G (size (row (x / (det g : ℂ), -a/D) g)) : ℂ) / 2) := by
  rw [Measure.volume_eq_prod,integral_prod]
  · congr 1
    funext x
    rw [← tone_wave,← integral_const_mul]
    congr 1
    funext y
    dsimp only
    rw [show -(a*y + b*x) / D = -b*x / D + -a / D * y by ring,
      e.map_add_eq_mul,mul_assoc]
  · exact (integrable_tone g).mono (by fun_prop) (by simp [norm_e])

lemma tone_lower (g : GL2 ℂ) (u a b : ℂ) :
    (∫ v : ℂ × ℂ, e (-(a*v.2 + b*v.1) / (det g : ℂ)) * tone (lower u * g) v) =
      e (-u * (a*b) / (det g : ℂ)) *
      ∫ v : ℂ × ℂ, e (-(a*v.2 + b*v.1) / (det g : ℂ)) * tone g v := by
  rw [full_wave, full_wave, ← integral_const_mul,
    ← integral_add_left_eq_self _ (u*a)]
  congr 1
  funext x
  rw [show -b * (u*a + x) / (det g : ℂ) =
    -u * (a*b) / (det g : ℂ) + -b*x / (det g : ℂ) by ring,
    e.map_add_eq_mul,mul_assoc,row_mul,map_mul,det_lower,one_mul]
  rw [show row ((u*a+x) / (det g : ℂ), -a / (det g : ℂ)) (lower u) =
    (x / (det g : ℂ), -a / (det g : ℂ)) by simp [row]; ring]

lemma envelope {K : Set (GL2 ℂ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ g ∈ K, ∀ v, ‖tone g v‖ ≤ G (‖v‖^2 / C) * C := by
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn continuous_R.continuousOn
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn
    (continuous_R.inv₀ (fun g => (R_pos _).ne')).continuousOn
  let C := max (max a b) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine ⟨C,hC,fun g hg v => ?_⟩
  rw [norm_tone,div_eq_mul_inv _ (R g)]
  refine mul_le_mul (G_antitone ?_) ?_ (inv_nonneg.mpr (R_pos _).le) (G_pos _).le
  · have hsize : ‖v‖^2 ≤ size v := by
      rw [Prod.norm_def,size,max_def]
      split <;> nlinarith
    exact div_le_div₀ ((sq_nonneg _).trans hsize) hsize (R_pos _)
      (((le_abs_self _).trans (ha _ hg)).trans
        ((le_max_left ..).trans (le_max_left ..)))
  · exact ((le_abs_self _).trans (hb _ hg)).trans
      ((le_max_right ..).trans (le_max_left ..))

lemma rapid {K : Set (GL2 ℂ)} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g ∈ K, ∀ v, ‖v‖^n * ‖tone g v‖ ≤ C := by
  obtain ⟨a,ha,h⟩ := envelope hK
  refine ⟨n.factorial * Real.exp a * a, by positivity, fun g hg v => ?_⟩
  calc
    _ ≤ (Real.exp ‖v‖ * n.factorial) * (G (‖v‖^2 / a) * a) :=
      mul_le_mul ((div_le_iff₀ (by positivity)).mp
        (Real.pow_div_factorial_le_exp _ (norm_nonneg _) n))
        (h g hg v) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_comm (Real.exp _), ← mul_assoc, mul_assoc _ (Real.exp _),G, ← Real.exp_add]
      gcongr
      rw [← mul_div_assoc]
      apply (add_le_of_le_sub_left ?_)
      rw [div_le_iff₀ ha]
      nlinarith [sq_nonneg (‖v‖ - a/2),
        mul_nonneg (show 0 ≤ 2*π-1 by linarith [Real.two_le_pi]) (sq_nonneg ‖v‖)]

end Theta.Clarina
end OAI.NumberTheory.RankCircuits.LT
