module

public import OAI.NumberTheory.Langlands.Separation.ChainGap
import OAI.NumberTheory.Langlands.GaussianClip
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-!
# Nonvanishing mass along projection chains

Gaussian width on slot sum implies, after a small number of slots
removed, positive width on a single slot (via symmetry).
This bounds below L¹ movement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Separation

open ArrayLens Score GaussianRows

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
    {L n m : ℕ}

theorem breeze_width {F G : WordScore L m E} (hf : F.L2) (hg : G.L2) :
    F.gwidth (breeze L m) - G.gwidth (breeze L m) ≤ 2 * Real.sqrt m * F.nd2 G :=
  (abs_le.mp (abs_sub_gwidth hf hg _ (Real.sqrt_nonneg _) (by
    intro i
    rw [breeze, var_wind, Real.sq_sqrt (by positivity), Fintype.card_fin]))).2

def gust (L : ℕ) (i : Fin n) : GaussianRows (Words L n) :=
  (fresh _).pull (slot _ i).get

variable {F : WordScore L n E}

theorem gust_place (F : WordScore L n E) (e : Fin n ↪ Fin m) (i : Fin n) :
    (place e F).gwidth (gust L (e i)) = F.gwidth (gust L i) :=
  gwidth_flag F (places e) (gust L i)

theorem SymmetricWord.gust_eq (h : SymmetricWord F) (i j : Fin n) :
    F.gwidth (gust L i) = F.gwidth (gust L j) := by
  rw [← gust_place F (Equiv.swap i j).toEmbedding i, h]
  simp

theorem gust_place_zero (hf : F.L2) (e : Fin n ↪ Fin m)
    {j} (hj : j ∉ Set.range e) :
    (place e F).gwidth (gust L j) = 0 :=
  gwidth_apart hf (apart_slots hj) _

theorem SymmetricWord.breeze_le (hs : SymmetricWord F) (hf : F.L2)
    (e : Fin n ↪ Fin m) (i : Fin n) :
    (place e F).gwidth (breeze L m) ≤ m * F.gwidth (gust L i) := calc
  _ ≤ ∑ j : Fin m, (place e F).gwidth (gust L j) := wind_le_sum (l2_place e hf) id
  _ ≤ ∑ _j : Fin m, F.gwidth (gust L i) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ Set.range e
    · obtain ⟨l,rfl⟩ := hj
      rw [gust_place, hs.gust_eq l i]
    · rw [gust_place_zero hf e hj]
      exact gwidth_nonneg hf _
  _ = _ := by simp

def stepMass (D : WordFamily L E) (n : ℕ) :=
  (D (n+1)).nd1 (place (Fin.castAddEmb 1) (D n))

@[simp] theorem stepMass_shifted (D : WordFamily L E) (k n) :
    stepMass (shifted D k) n = stepMass D (k+n) := by
  rw [stepMass, place_shifted_front, shifted, nd1_absorb]
  rfl

namespace SlotChain

variable [QLinear C] {D : WordFamily L E} (h : SlotChain m D) {κ H : ℝ}

include h

theorem gust_high (hκ : 0 < κ) (hg : m * κ ≤ (D m).gwidth (breeze L m))
    (hH : stepSq D (m-1) ≤ H) (hn : n ≤ m)
    (hgap : ((m:ℝ)-n) * H ≤ (κ/4)^2 * m) (i : Fin n) :
    κ/2 ≤ (D n).gwidth (gust L i) := by
  let e := Fin.castLEEmb hn
  have hd : (D m).nd2 (place e (D n)) ≤ κ/4 * Real.sqrt m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine (h.chord_high hn le_rfl).trans (le_trans ?_ hgap)
    exact mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr (by exact_mod_cast hn))
  have hxy := (breeze_width (h.l2 m) (l2_place e (h.l2 _))).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [show 2 * Real.sqrt m * (κ/4 * Real.sqrt m) = κ/2 * Real.sqrt m ^ 2 by ring,
    Real.sq_sqrt (by positivity)] at hxy
  have hm : 0 < m := by have := i.isLt; omega
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < m)
  linarith [(h.sym hn).breeze_le (h.l2 _) e i]

private theorem mass_high_aux (hκ : 0 < κ) (hg : m * κ ≤ (D m).gwidth (breeze L m))
    (hH : stepSq D (m-1) ≤ H) (hn : n < m)
    (hgap : ((m:ℝ)-(n+1 : ℕ)) * H ≤ (κ/4)^2 * m)
    {T : ℝ} (hT : 0 < T)
    (ht : 2 * (M8 / T^3) * Real.sqrt H ≤ κ/4) :
    κ/(8*T) ≤ stepMass D n := by
  have high := h.gust_high hκ hg hH hn hgap (Fin.last n)
  have tail := (abs_le.mp (abs_sub_gwidth_tail (h.l2 (n+1))
    (l2_place (Fin.castAddEmb 1) (h.l2 n)) (gust L (Fin.last n))
    (fun i => var_fresh (i (Fin.last n))) hT)).2
  rw [gust_place_zero (h.l2 n) _ (last_new n)] at tail
  have hd : (D (n+1)).nd2 (place (Fin.castAddEmb 1) (D n)) ≤ Real.sqrt H :=
    Real.le_sqrt_of_sq_le ((h.step_mono (by omega : n ≤ m-1) (by omega)).trans hH)
  rw [stepMass, div_le_iff₀ (by positivity)]
  have hs : 0 ≤ 2 * (M8 / T^3) := by have := M8_nonneg; positivity
  linarith [mul_le_mul_of_nonneg_left hd hs]

end SlotChain

open Filter _root_.Topology

theorem mass_high {κ : ℝ} (hκ : 0 < κ) (H : ℝ) :
    ∃ η > 0, ∀ {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    {E : C} {L n m : ℕ} {D : WordFamily L E},
    SlotChain m D →
    m * κ ≤ (D m).gwidth (breeze L m) →
    stepSq D (m-1) ≤ H →
    n < m →
    ((m:ℝ)-(n+1 : ℕ)) * H ≤ (κ/4)^2 * m →
    η ≤ stepMass D n := by
  have ht : Tendsto (fun T : ℝ => 2 * (M8 / T^3) * Real.sqrt H) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := M8)).div_atTop
      (tendsto_pow_atTop (n := 3) (by decide))).const_mul 2 |>.mul_const (Real.sqrt H)
  obtain ⟨T,hT,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (ge_mem_nhds (by positivity : 0 < κ/4)))).exists
  exact ⟨κ/(8*T), by positivity, fun hc hg hh hn hgap =>
    hc.mass_high_aux hκ hg hh hn hgap hT h⟩

end OAI.NumberTheory.Langlands.Separation
