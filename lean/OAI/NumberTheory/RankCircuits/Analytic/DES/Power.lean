module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Wash

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta Tally
open scoped ComplexConjugate

def center (u : ℝ) : ℂ := ⟨1/2,u⟩

lemma center_neg (u) : center (-u) = conj (center u) := rfl

lemma tone_neg (u t : ℝ) : tone (-u) t = conj (tone u t) := by
  rw [tone,tone,← Complex.exp_conj]
  simp

lemma flash_conj (A : Band) (z : ℂ) : flash A (conj z) = conj (flash A z) := by
  simp [flash,ph,← Complex.exp_conj]

lemma flash_center_ne (A : Band) (u) : flash A (center u) ≠ 0 :=
  flash_ne _ (by change (0:ℝ)<1/2; cash)

/-- Complex volume on the center line. -/
def sound (A : Band) (u i : ℝ) :=
  flash (exactBand A i) (center u) * tone (-u) i

lemma sound_zero (A : Band) (u) : sound A u 0 = flash A (center u) := by
  simp [sound,exactBand,tone]


def chord (A : Band) (t : Finset ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  ∑ i ∈ insert 0 t, f i * sound A u i

variable (K : Type) [Field K] [NumberField K]

def power (A : Band) (t : Finset ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ insert 0 t, ∑ j ∈ insert 0 t, f i * f j * ping K A i j

/-- Frequency-domain form. -/
def energy (g : ℝ → ℂ) :=
  ∑' w : Spectrum K, w.mass * ‖g w.z.im‖^2

variable {K} [IsGalois ℚ K]

lemma sound_sum (rh : RH K) (A : Band) (i j : ℝ) :
    HasSum (fun w : Spectrum K =>
      w.mass * sound A w.z.im i * conj (sound A w.z.im j)) (ping K A i j : ℂ) := by
  refine (kernel_sum K (exactBand A i) (exactBand A j) i j).congr_fun (fun w => ?_)
  have eq : center w.z.im = w.z := Complex.ext (rh w).symm rfl
  have dual : 1-w.z = conj w.z := by
    apply Complex.ext
    · rw [Complex.sub_re,Complex.one_re,Complex.conj_re]; cash [rh w]
    · simp
  have coinEq : coin w.z = w.mass := by
    rw [coin,Spectrum.mass,dual,Complex.mul_conj,Complex.norm_conj,
      ← sq,← Complex.normSq_eq_norm_sq,one_div,Complex.ofReal_inv]

  have car : carrier w.z (j-i) = tone (-w.z.im) i * tone w.z.im j := by
    have half : w.z-1/2 = w.z.im * Complex.I := by
      apply Complex.ext <;> simp [rh w]
    rw [carrier,half,tone,tone,← Complex.exp_add,Complex.ofReal_sub,Complex.ofReal_neg]
    congr 1; ring
  rw [sound,sound,eq,toll,dual,flash_conj,coinEq,car,map_mul, ← tone_neg,neg_neg]
  ac_rfl

lemma ping_diag (rh : RH K) (A : Band) (i) : 0 ≤ ping K A i i := by
  apply HasSum.nonneg (L := .unconditional _) (g := fun w : Spectrum K => w.mass * ‖sound A w.z.im i‖^2)
    (fun w => mul_nonneg w.mass_pos.le (sq_nonneg _))
  apply Complex.hasSum_ofReal.mp
  exact (sound_sum rh A i i).congr_fun (fun w => by
    rw [mul_assoc,Complex.mul_conj,Complex.ofReal_mul,Complex.normSq_eq_norm_sq])

lemma power_eq (rh : RH K) (A : Band) (t : Finset ℝ) (f : ℝ → ℝ) :
    power K A t f = energy K (chord A t f) := by
  symm
  apply HasSum.tsum_eq
  apply Complex.hasSum_ofReal.mp
  rw [power,Complex.ofReal_sum]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  refine (hasSum_sum (fun i _ => hasSum_sum
    (fun j _ => (sound_sum rh A i j).mul_left ((f i:ℂ) * f j)))).congr_fun (fun w => ?_)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, chord,
    map_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul,Complex.conj_ofReal]
  ac_rfl

attribute [local instance] ratGal

omit [IsGalois ℚ K] in
lemma ping_symm (A : Band) (i j : ℝ) : ping K A i j = ping K A j i :=
  kernel_symm ..

omit [IsGalois ℚ K] in
lemma ideal_symm (A : Band) (a : ℝ → ℝ) (i j : ℝ) :
    ideal K A a i j = ideal K A a j i := by
  rw [ideal,mul_comm (a i), ping_symm (K := K),ping_symm (K := ℚ)]
  rfl

lemma power_bound (rat : RH ℚ) (rh : RH K) (A : Band) (t : Finset ℝ)
    (f a : ℝ → ℝ) (h : ∀ i ∈ insert 0 t, Hue K (a i)) (one : a 0 = 1)
    {m : ℕ} (low : f 0 = m) :
    2 * (down K A m + payPairs t f (ideal K A a)) ≤
      power ℚ A t f + power K A t (a * f) - power ℚ A t (a * f) := by
  let r (i j) := f i * f j * ideal K A a i j
  have total :
      power ℚ A t f + power K A t (a * f) - power ℚ A t (a * f) =
      ∑ i ∈ insert 0 t, ∑ j ∈ insert 0 t, r i j := by
    unfold power
    focus_sum; intro i
    focus_sum; intro j
    dsimp [r,ideal,blend]
    cash
  rw [total, ← pairs_expand, add_comm (down ..), mul_add]
  apply add_le_add
  · unfold payPairs r
    focus_sum; intro p
    rw [ideal_symm A a p.2 p.1]; cash
  · have nn (i) (hi : i ∈ insert 0 t) : 0 ≤ r i i := by
      cash [(h i hi).abs,ping_diag rat A i,ping_diag rh A i] unfold [ideal,blend]
    apply le_trans _ (Finset.single_le_sum nn (Finset.mem_insert_self 0 t))
    simp only [r,low,ideal,one,blend,ping,exactBand,ite_true,down]
    cash

open scoped Topology

variable (K)

/-- Energy convergence for eventually uniformly bounded waveforms. -/
lemma energy_limit {I : Type} {l : Filter I} {g : I → ℝ → ℂ} {z : ℝ → ℂ} {M : ℝ}
    (bound : ∀ᶠ i in l, ∀ u, ‖g i u‖ ≤ M)
    (lim : ∀ w : Spectrum K, Tendsto (fun i => g i w.z.im) l (𝓝 (z w.z.im))) :
    Tendsto (fun i => energy K (g i)) l (𝓝 (energy K z)) := by
  apply tendsto_tsum_of_dominated_convergence ((summable_mass K).mul_right (M^2))
  · intro w
    exact ((lim w).norm.pow 2).const_mul _
  · filter_upwards [bound] with i h w
    rw [Real.norm_of_nonneg (mul_nonneg w.mass_pos.le (sq_nonneg _))]
    gcongr
    · exact w.mass_pos.le
    · exact h _

omit [IsGalois ℚ K] in
lemma energy_zero : energy K (fun _ => 0) = 0 := by simp [energy]

end OAI.NumberTheory.RankCircuits.DES
