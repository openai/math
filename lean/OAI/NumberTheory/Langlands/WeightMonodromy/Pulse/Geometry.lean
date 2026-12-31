module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Heat
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Ball

/-!
# Gates and leakage

For guard projection at a cut in the angular square. The profile is
the positive part of a steep affine function on that face, zero on
the other faces. It is sufficiently warm on the desired side. We
estimate the leakage of price to the other side in terms of the
steepness parameter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open Analysis.Langlands.Square MeasureTheory Filter Set

private lemma face_size (i : Face) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ω.real ({i} ×ˢ Icc (x-r) (x+r)) ≤ 2*area⁻¹*r := by
  let s := Icc (x-r) (x+r)
  have he : edge s ≤ volume s := by
    rw [edge,withDensity_apply _ measurableSet_Icc]
    refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal 1)
      (fun t => ENNReal.ofReal_le_ofReal (density_le t))) ?_
    rw [setLIntegral_const, ENNReal.ofReal_one, one_mul]
    exact Measure.restrict_apply_le ..
  dsimp only [s] at he
  rw [Real.volume_Icc, show x+r-(x-r) = 2*r by ring] at he
  have he' := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (by positivity)] at he'
  rw [Measure.real, ω, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← area, angles, Measure.prod_prod, Measure.count_singleton, one_mul]
  rw [mul_comm 2 (area⁻¹), mul_assoc]
  exact mul_le_mul_of_nonneg_left he' (inv_nonneg.mpr area_pos.le)

structure Gate where
  i : Face
  x : ℝ
  σ : ℝ
  edge : |x| ≤ 1
  sign : |σ| = 1

namespace Gate

variable (g : Gate) {X H δ : ℝ}

/-- Retain angles on the wanted side of the boundary. -/
def pass (a : Angle) : Prop := a.1 = g.i ∧ 0 ≤ g.σ * (a.2 - g.x)

def slope (X H : ℝ) (j : Face) := if j = g.i then H*X*g.σ else 0

def offset (X H : ℝ) (j : Face) := if j = g.i then H - H*X*g.σ*g.x else 0

def heat (X H : ℝ) (a : Angle) :=
  max (g.slope X H a.1 * a.2 + g.offset X H a.1) 0

lemma continuous : Continuous (g.heat X H) :=
  (((continuous_of_discreteTopology (f := g.slope X H) |>.comp continuous_fst).mul
    continuous_snd).add
    ((continuous_of_discreteTopology (f := g.offset X H)).comp continuous_fst)).max
      continuous_const

lemma heat_nonneg (a) : 0 ≤ g.heat X H a := le_max_right ..

lemma heat_on {a : Angle} (ha : a.1 = g.i) :
    g.heat X H a = max ((1 + X * (g.σ * (a.2 - g.x))) * H) 0 := by
  rw [heat,slope,offset,ite_eq_left ha,ite_eq_left ha]
  congr 1
  ring

lemma heat_off {a : Angle} (ha : a.1 ≠ g.i) :
    g.heat X H a = 0 := by
  rw [heat,slope,offset,ite_eq_right ha,ite_eq_right ha,zero_mul,add_zero,max_self]

lemma warm (hX : 0 ≤ X) (hH : 0 ≤ H) {a : Angle} (h : g.pass a) :
    H ≤ g.heat X H a := by
  rw [heat_on _ h.1]
  exact le_max_of_le_left (le_mul_of_one_le_left hH
    (le_add_of_nonneg_right (mul_nonneg hX h.2)))

lemma heat_bound (hX : 1 ≤ X) (hH : 0 ≤ H) {a : Angle} (ha : a ∈ arc) :
    g.heat X H a ≤ (3*X)*H := by
  have hX' := zero_le_one.trans hX
  have hn : 0 ≤ 3*X*H := by positivity
  by_cases h : a.1 = g.i
  · rw [heat_on _ h]
    refine max_le (mul_le_mul_of_nonneg_right ?_ hH) hn
    have ha' : g.σ * (a.2 - g.x) ≤ 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,g.sign,one_mul]
      exact (abs_sub _ _).trans <| (add_le_add (mem_arc.mp ha) g.edge).trans (by norm_num)
    exact (add_le_add hX (mul_le_mul_of_nonneg_left ha' hX')).trans (le_of_eq (by ring))
  · rw [heat_off _ h]; exact hn

lemma charge_bound (hX : 1 ≤ X) (hH : 0 ≤ H) (hδ : 0 ≤ δ) (s) :
    charge δ (g.heat X H) s ≤ (3*X)^2 * chi δ H := by
  refine le_trans ?_ (chi.scale hH (by linarith))
  apply charge.bound hδ (mul_nonneg (by linarith) hH) g.continuous
  exact ae_arc.mono (fun _ h => ⟨g.heat_nonneg _, g.heat_bound hX hH h⟩)

lemma heat_tail (hX : 0 < X) (hH : 0 ≤ H)
    {a : Angle} (ha : ¬g.pass a) (hn : g.heat X H a ≠ 0) :
    g.heat X H a ≤ H ∧ a.1 = g.i ∧ |a.2 - g.x| ≤ X⁻¹ := by
  have hi : a.1 = g.i := by by_contra h; exact hn (g.heat_off h)
  rw [heat_on _ hi] at hn ⊢
  have hl : g.σ * (a.2 - g.x) ≤ 0 := le_of_not_ge (fun h => ha ⟨hi,h⟩)
  refine ⟨max_le (mul_le_of_le_one_left hH
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hX.le hl))) hH, hi, ?_⟩
  rw [← one_mul |a.2 - g.x|, ← g.sign, ← abs_mul, abs_of_nonpos hl,
    ← one_div, le_div_iff₀' hX, mul_neg, neg_le_iff_add_nonneg]
  exact le_of_not_ge (fun h => hn (max_eq_right (mul_nonpos_of_nonpos_of_nonneg h hH)))

lemma leak (hX : 0 < X) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    {s t : Set Angle} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : t ⊆ s)
    (hp : ∀ a ∈ arc, a ∈ s → g.pass a → a ∈ t) :
    charge δ (g.heat X H) s - charge δ (g.heat X H) t ≤
      (2*area⁻¹*X⁻¹)*chi δ H := by
  rw [charge.sub g.continuous ht h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (face_size g.i g.x (inv_nonneg.mpr hX.le)) (chi.nonneg hδ hH))
  apply charge.bound_on hδ hH g.continuous (hs.diff ht)
    ((measurableSet_singleton _).prod measurableSet_Icc)
  filter_upwards [ae_arc] with a ha has
  refine or_iff_not_imp_left.mpr (fun hn => ?_)
  obtain ⟨h',hi,hx⟩ := g.heat_tail hX hH (mt (hp a ha has.1) has.2) hn
  obtain ⟨h1,h2⟩ := abs_sub_le_iff.mp hx
  exact ⟨⟨g.heat_nonneg _,h'⟩,hi,sub_le_comm.mp h2,sub_le_iff_le_add'.mp h1⟩

open Real hiding Angle

variable {U : ℝ}

private lemma select_ball (K : GField) {w : ℝ}
    (hU : 50 ≤ U) (hw : 0 ≤ w) (hw' : w ≤ U + 18*log U) :
    ∃ r ≥ 0, r ≤ exp (w + 18 * log U) ∧
      log (Nat.card (Ball K (r+exp w))) - log (Nat.card (Ball K r)) ≤
        K.d*(U^15)⁻¹ ∧
      log (Nat.card (Ball K (r+exp w))) ≤ K.d * U^2 := by
  have hU0 : 0 < U := by linarith
  have hU1 : 1 ≤ U := by linarith
  let n := ⌈U^17⌉₊
  have hn : U^17 ≤ n := Nat.le_ceil _
  have he : U^2 ≤ (n:ℝ)*(U^15)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]; exact hn
  have hn' : 2*n+1 ≤ U^18 := by
    have h : (n:ℝ) < U^17+1 := Nat.ceil_lt_add_one (by positivity)
    rw [pow_succ]
    exact le_trans (b := U^17*50) (by linarith [one_le_pow₀ (n := 17) hU1])
      (mul_le_mul_of_nonneg_left hU (by positivity))
  have hs : 2 * (n * exp w) + 1 ≤ exp (w + 18 * log U) := by
    rw [exp_add,show (18:ℝ) = ((18:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hU0,
      mul_comm (exp w)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hn' (exp_pos _).le)
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add le_rfl (one_le_exp_iff.mpr hw)
  have hs' := hs.trans (exp_le_exp.mpr (show w + 18 * log U ≤ U^2 from by
    linarith [log_le_sub_one_of_pos hU0, mul_le_mul_of_nonneg_left hU hU0.le]))
  obtain ⟨r,hr,hsr,hle⟩ := ball_cheap (K := K) (exp_pos w).le
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hn)) hs' he
  refine ⟨r,hr,?_,sub_le_iff_le_add'.mpr hle, log_card_ball_le (by positivity) ?_⟩
  · linarith only [hs,hsr,hr,exp_pos w]
  exact le_trans (by gcongr) hs'

private lemma coeff (hU : 50 ≤ U) :
    U^2 * (2 * U * (U^5)⁻¹) + (U^15)⁻¹ * (3 * U^5)^2 ≤ 1 / U / 2 := by
  have hU0 : 0 < U := by linarith
  field_simp
  have h : 1 ≤ U^3 := one_le_pow₀ (by linarith)
  linarith [mul_le_mul_of_nonneg_left hU (show 0 ≤ U^3 by positivity)]

lemma price_ball (K : GField) {w : ℝ}
    (hU : 50 ≤ U) (hU' : area⁻¹ ≤ U)
    (hw : 0 ≤ w) (hw' : w ≤ U + 18*log U)
    (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    {s t : Set Angle} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : t ⊆ s)
    (hp : ∀ a ∈ arc, a ∈ s → g.pass a → a ∈ t) :
    ∃ r ≥ 0, r ≤ exp (w + 18 * log U) ∧
      log (Nat.card (Ball K (r+exp w))) * charge δ (g.heat (U^5) H) s -
        log (Nat.card (Ball K r)) * charge δ (g.heat (U^5) H) t ≤
      K.d * chi δ H / U / 2 := by
  have hU0 : 0 < U := by linarith
  have hc := chi.nonneg hδ hH
  obtain ⟨r,hr,hwr,hle,hcard⟩ := select_ball K hU hw hw'
  refine ⟨r,hr,hwr,?_⟩
  let c := charge δ (g.heat (U^5) H)
  let b := log (Nat.card (Ball K (r+exp w)))
  let a := log (Nat.card (Ball K r))
  have hb : 0 ≤ b := by
    have := nonempty_ball (K := K) (r := r+exp w) (by positivity)
    exact log_nonneg (Nat.one_le_cast.mpr Nat.card_pos)
  have ht0 : 0 ≤ c t := charge.nonneg hδ (Eventually.of_forall (g.heat_nonneg))
  have hl : c s - c t ≤ 2*U*(U^5)⁻¹*chi δ H := by
    refine (g.leak (by positivity) hH hδ hs ht h hp).trans ?_
    gcongr
  change b*c s - a*c t ≤ _
  calc
    _ = b*(c s - c t) + (b-a)*c t := by ring
    _ ≤ K.d*U^2 * (2*U*(U^5)⁻¹*chi δ H) +
          K.d*(U^15)⁻¹ * ((3*U^5)^2 * chi δ H) :=
        add_le_add (mul_le_mul_of_nonneg hcard hl hb (by positivity))
          (mul_le_mul hle (g.charge_bound (one_le_pow₀ (by linarith)) hH hδ _) ht0 (by positivity))
    _ = K.d*chi δ H * (U^2 * (2 * U * (U^5)⁻¹) + (U^15)⁻¹ * (3 * U^5)^2) := by ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left (coeff hU) (by positivity))
      (le_of_eq (by ring))

end Gate
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
