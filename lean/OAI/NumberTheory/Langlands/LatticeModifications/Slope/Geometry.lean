module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.API
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Digit box geometry

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope

open Set Filter Topology

structure Strict (K : Type) [NontriviallyNormedField K] (t : ℝ) : Prop where
  pos : 0 < t
  valued : ∃ z : K, ‖z‖ = Real.exp t

lemma small (K : Type) [NontriviallyNormedField K] [IsAlgClosed K] :
    ∃ᶠ t in 𝓝[>] 0, Strict K t := by
  obtain ⟨z, hz⟩ := NormedField.exists_lt_norm K 1
  rw [frequently_nhdsWithin_iff, frequently_iff]
  intro U hU
  obtain ⟨n, hn, hm⟩ := ((eventually_gt_atTop 0).and <|
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log ‖z‖)).eventually
      (eventually_mem_set.mpr hU)).exists
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp := div_pos (Real.log_pos hz) hn'
  refine ⟨_, hm, ⟨hp, ?_⟩, hp⟩
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z hn
  refine ⟨w, (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le hn.ne').mp ?_⟩
  rw [← norm_pow, hw, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn'.ne',
    Real.exp_log (one_pos.trans hz)]

variable {K : Type} [NontriviallyNormedField K]

section

open IsUltrametricDist
variable [IsUltrametricDist K] {x y z : K} {r : ℝ}

lemma uadd (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (norm_add_le_max x y).trans (max_le h k)

lemma usub (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact uadd h (by rwa [norm_neg])

lemma utrans (h : ‖x - y‖ ≤ r) (k : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r := by
  simpa using uadd h k

lemma ueq (h : ‖x - y‖ < r) (k : ‖y‖ = r) : ‖x‖ = r := by
  subst r
  simpa [max_eq_right h.le] using norm_add_eq_max_of_norm_ne_norm h.ne

end

namespace Pit.Window

variable {α X Y : Type} {P : Pit α X Y} (W : P.Window K) {d e : α → ℝ}

lemma band_closed : W.band ⊆ Icc W.lo W.hi :=
  fun _ hd => ⟨fun i => (hd i).1.le, fun i => (hd i).2.le⟩

lemma open_band [Fintype α] : IsOpen W.band := by
  have : W.band = ⋂ i, (fun d : α → ℝ => d i) ⁻¹' Ioo (W.lo i) (W.hi i) := by
    ext; simp [band]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

def r (d : α → ℝ) (i : α) : ℝ := Real.exp (W.lo i - d i)

lemma r_pos (d : α → ℝ) (i : α) : 0 < W.r d i := Real.exp_pos _

lemma r_le {i : α} (h : d i ≤ e i) : W.r e i ≤ W.r d i :=
  Real.exp_le_exp.mpr (sub_le_sub_left h _)

lemma r_lt {i : α} (h : d i < e i) : W.r e i < W.r d i :=
  Real.exp_lt_exp.mpr (sub_lt_sub_left h _)

lemma r_small (h : d ∈ W.band) (i : α) : W.r d i ≤ 1 :=
  Real.exp_le_one_iff.mpr (sub_nonpos.mpr (h i).1.le)

lemma r_eq {i : α} {t} (h : d i - e i = t) : W.r d i * Real.exp t = W.r e i := by
  simp only [r, ← Real.exp_add, ← h, sub_add_sub_cancel]

variable {W} {x x' : X} {a b : α → K} {p : Y → ℝ}

lemma Roots.mem (h : W.Roots x a) (hd : d ∈ W.band) {y} :
    y ∈ P.box x d ↔ y ∈ P.box W.x W.lo ∧ ∀ i, ‖W.digit y i - a i‖ ≤ W.r d i := by
  rw [h (W.band_closed hd)]; rfl

variable [IsUltrametricDist K]

lemma Roots.value (h : W.Roots x a) (h' : W.Roots x' b) (hd : d ∈ W.band)
    (close : ∀ i, ‖a i - b i‖ ≤ W.r d i) :
    P.value p x d = P.value p x' d := by
  unfold Pit.value
  suffices P.box x d = P.box x' d from by rw [this]
  ext y; rw [h.mem hd, h'.mem hd]
  exact ⟨fun ⟨hy,g⟩ => ⟨hy,fun i => utrans (g i) (close i)⟩,
    fun ⟨hy,g⟩ => ⟨hy,fun i => utrans (g i) (by rw [norm_sub_rev]; exact close i)⟩⟩

lemma Roots.central (h : W.Roots x a) (hd : d ∈ W.band)
    (close : ∀ i, ‖a i‖ ≤ W.r d i) :
    P.value p x d = P.value p W.x d :=
  h.value W.roots_zero hd (by simpa)

lemma Roots.step (h : W.Roots x a) (bdd : BddBelow (range p)) (hd : d ∈ W.band)
    {y : Y} {v : α → K} (close : ∀ i, ‖W.digit y i + v i - a i‖ ≤ W.r d i) :
    ∀ y' ∈ W.step y v, P.value p x d ≤ p y' := by
  intro y' hy
  exact P.value_le bdd ((h.mem hd).mpr
    ⟨hy.1, fun i => utrans ((hy.2 i).trans (W.r_le (hd i).2.le)) (close i)⟩)

end Pit.Window

end OAI.NumberTheory.Langlands.LatticeModifications.Slope
