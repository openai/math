module

public import OAI.NumberTheory.ShaFiniteness.Flags.Rescore
public import OAI.NumberTheory.ShaFiniteness.Flags.ScoreOrder
public import OAI.NumberTheory.ShaFiniteness.Thermal.Game.Support

/-!
## Thermal mass from a score

Using the exponential divided by the exponent (so the transform
is monotone for either sign), read the mass on cuts via the flag
pairing. Negative exponent gives submodular, positive gives supermodular.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Real

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L]

def heat (a : ℝ) (x : F L) : F L := rescore (fun t => exp (a*t) / a) x

omit [FlagTheory.{u}] in
lemma heatFn_mono (a : ℝ) : Monotone (fun t => exp (a*t) / a) := by
  intro t s h
  rcases le_total 0 a with h'|h'
  · exact div_le_div_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h h')) h'
  · exact div_le_div_of_nonpos_of_le h' (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h h'))

def pot (a : ℝ) (x : F L) (U : L) : ℝ := pair (indic U) (heat a x)
def mass (a : ℝ) (x : F L) (U : L) : ℝ := a * pot a x U

variable (a : ℝ) {x y : F L}

lemma heat_mem {S} (hs : MaxFlat S) (hx : x ∈ S) (cx : Capped x) :
    heat a x ∈ S := hs.rescore_mem (heatFn_mono a) hx cx

lemma heat_lives {D} (hx : Lives D x) (cx : Capped x) : Lives D (heat a x) :=
  hx.rescore (heatFn_mono a) cx

lemma ae_heat {S μ} (hs : MaxFlat S) (m : ScoreLaw S μ) (hx : x ∈ S) (cx : Capped x) :
    ∀ᵐ ω ∂μ, ω (heat a x) = exp (a * ω x) / a :=
  m.ae_rescore hs (heatFn_mono a) (by fun_prop) hx cx

lemma pot_supermod (x : F L) : Supermod (pot a x) := by
  intro U V
  unfold pot indic
  rw [ind_inf, ind_sup]
  exact pair_supermod ..

lemma pot_mono (cx : Capped x) (cy : Capped y) (h : x ≤ y) (I : Seg L) :
    I.d (pot a x) ≤ I.d (pot a y) := by
  have hp := pair_mono_diff (ind_mono (X := F L) I.fst_le_snd)
    (show heat a x ≤ heat a y from rescore_mono (heatFn_mono a) cx cy h)
  exact hp

lemma pot_shift (cx : Capped x) (s : ℝ) (U : L) :
    pot a (shift x s) U = exp (a*s) * pot a x U := by
  obtain ⟨S,hs,hx,-⟩ := exists_maxFlat_pair x x
  obtain ⟨μ,m⟩ := hs.scores
  have he : heat a (shift x s) = dil (exp (a*s)) (heat a x) := by
    have hs' := hs.shift_mem hx s
    refine m.eq_of_ae hs (heat_mem a hs hs' (cx.shift _))
      (hs.flat.dil_mem (heat_mem a hs hx cx) _) ?_
    filter_upwards [ae_heat a hs m hs' (cx.shift _), m.ae_shift hx s,
      m.ae_dil (heat_mem a hs hx cx) (exp_pos (a*s)).le, ae_heat a hs m hx cx]
      with ω h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄,mul_add,exp_add]
    ring
  unfold pot
  rw [he, pair_dil_right (exp_pos _).le]

lemma d_pot_shift (cx : Capped x) (s : ℝ) (I : Seg L) :
    I.d (pot a (shift x s)) = exp (a*s) * I.d (pot a x) := by
  simp [Seg.d, pot_shift a cx, mul_sub]

lemma d_mass (x : F L) (I : Seg L) :
    I.d (mass a x) = a * I.d (pot a x) := by simp [Seg.d, mass, mul_sub]


lemma d_mass_shift (cx : Capped x) (s : ℝ) (I : Seg L) :
    I.d (mass a (shift x s)) = exp (a*s) * I.d (mass a x) := by
  rw [d_mass, d_mass, d_pot_shift a cx, mul_left_comm]

variable {a : ℝ}

lemma mass_eq {S μ} (hs : MaxFlat S) (m : ScoreLaw S μ) (hx : x ∈ S) (cx : Capped x)
    {U : L} (hu : indic U ∈ S) (ha : a ≠ 0) :
    mass a x U = ∫ ω, ω (indic U) * exp (a * ω x) ∂μ := by
  have h := m.integral_mul hu (heat_mem a hs hx cx)
  rw [one_mul] at h
  unfold mass pot
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_heat a hs m hx cx] with ω e
  rw [e]
  field_simp

lemma int_mass {S μ} (hs : MaxFlat S) (m : ScoreLaw S μ) (hx : x ∈ S) (cx : Capped x)
    {U : L} (hu : indic U ∈ S) (a : ℝ) :
    Integrable (fun ω => ω (indic U) * exp (a * ω x)) μ := by
  exact m.int_two hs hu hx (inCap_ind _).capped cx (f := fun u v => u * exp (a*v))
    (by fun_prop)

lemma d_mass_mono (ha : 0 ≤ a) (cx : Capped x) (cy : Capped y) (h : x ≤ y) (I : Seg L) :
    I.d (mass a x) ≤ I.d (mass a y) := by
  rw [d_mass, d_mass]
  exact mul_le_mul_of_nonneg_left (pot_mono a cx cy h I) ha

lemma d_mass_anti (ha : a ≤ 0) (cx : Capped x) (cy : Capped y) (h : x ≤ y) (I : Seg L) :
    I.d (mass a y) ≤ I.d (mass a x) := by
  rw [d_mass, d_mass]
  exact mul_le_mul_of_nonpos_left (pot_mono a cx cy h I) ha

lemma mass_zero (ha : a ≠ 0) : mass a (0 : F L) = len := by
  ext U
  obtain ⟨S,hs,hx,hu⟩ := exists_maxFlat_pair (0 : F L) (indic U)
  obtain ⟨μ,m⟩ := hs.scores
  rw [mass_eq hs m hx capped_zero hu ha]
  calc
    _ = ∫ ω, ω (indic U) ∂μ := by
      apply integral_congr_ae
      filter_upwards [m.ae_zero] with ω e
      simp [e]
    _ = _ := by rw [m.integral hu, one_mul, len_ind]

lemma d_mass_anchor (ha : a ≠ 0) (t : ℝ) (I : Seg L) :
    I.d (mass a (anchor t)) = exp (a*t) * I.d len := by
  rw [anchor, d_mass_shift _ capped_zero, mass_zero ha]

lemma mass_strict (ha : a ≠ 0) (cx : Capped x) : StrictMono (mass a x) := by
  intro U V huv
  let I : Seg L := Seg.mk huv.le
  have hp (t) : 0 < I.d (mass a (anchor t)) := by
    rw [d_mass_anchor ha]
    exact mul_pos (exp_pos _) (sub_pos.mpr (strictMono_len huv))
  rw [← sub_pos]
  change 0 < I.d (mass a x)
  obtain ⟨l,u,h₁,h₂⟩ := (show Capped x from cx)
  rcases le_total 0 a with h|h
  · exact (hp l).trans_le (d_mass_mono h (capped_anchor _) cx h₁ _)
  · exact (hp u).trans_le (d_mass_anti h cx (capped_anchor _) h₂ _)

lemma mass_bot (a : ℝ) (x : F L) : mass a x ⊥ = 0 := by
  rw [mass, pot, show indic (⊥ : L) = 0 from ind_bot, pair_zero_left, mul_zero]

end OAI.NumberTheory.ShaFiniteness.Thermal
