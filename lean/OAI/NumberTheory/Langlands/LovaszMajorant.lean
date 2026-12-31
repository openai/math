module

public import OAI.NumberTheory.Langlands.Lovasz
public import OAI.NumberTheory.Langlands.Majorant
public import OAI.NumberTheory.Langlands.ScoreDegree
public import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Score.Concavity
import OAI.NumberTheory.Langlands.ERealIntegral

/-!
# Lovász extension majorized by pairing

Under the natural mixed integrability condition. In particular for bounded
flags, and for square integrable flags when HN is square integrable.
The majorant is sharp on flags whose levels are tight.
-/

@[expose] public section

open MeasureTheory

namespace OAI.NumberTheory.Langlands

open Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] {F G : Score L}

namespace Score

/-- Integrability condition for pairing. -/
def Pairable (F G : Score L) : Prop :=
  Integrable (fun p => p.1 * p.2) (F.pairLaw G)

variable [CutOK L]

theorem _root_.OAI.NumberTheory.Langlands.Grid.Realizes.pairable_iff
    {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {g : Grid Ω L} {x y}
    (rf : g.Realizes F x) (rg : g.Realizes G y) :
    F.Pairable G ↔ Integrable (fun t => x t * y t) g.law := by
  rw [Pairable, rf.pairLaw rg]
  exact integrable_map_measure (by fun_prop) (rf.meas.prodMk rg.meas).aemeasurable

theorem L2.pairable (hf : F.L2) (hg : G.L2) : F.Pairable G := by
  rw [Pairable, ← law_pairGrid]
  exact (F.realizes_fst G).integrable_mul (F.realizes_snd G) hf hg

theorem L1.pairable (hf : F.L1) (hg : G.Bounded) : F.Pairable G := by
  rw [Pairable, ← law_pairGrid]
  exact (F.realizes_fst G).integrable_mul_right (F.realizes_snd G) hf hg

@[symm] theorem Pairable.symm (h : F.Pairable G) : G.Pairable F := by
  rw [(F.realizes_snd G).pairable_iff (F.realizes_fst G), law_pairGrid]
  simpa only [mul_comm, Pairable] using h

theorem Bounded.pairable (hf : F.Bounded) (hg : G.L1) : F.Pairable G :=
  (hg.pairable hf).symm

theorem layer_degree (hf : F.L1) (G : Score L) (t : ℝ) :
    F.degree.layer G t = ↑(F.pairLayer G t) := by
  simp only [pairLayer, Degree.layer, degree_apply hf, pair_ind_top, EReal.coe_sub]
  split <;> rfl

theorem admissible_degree (hf : F.L1) (h : F.Pairable G) : F.degree.Admissible G := by
  rw [Degree.Admissible, funext (layer_degree hf G)]
  exact (pair_by_layer hf h).1.upperIntegrable

theorem lovasz_degree (hf : F.L1) (h : F.Pairable G) :
    F.degree.lovasz G = ↑(F.pair G) := by
  obtain ⟨hi,he⟩ := pair_by_layer hf h
  rw [Degree.lovasz, funext (layer_degree hf G), he]
  exact eIntegral_coe hi

end Score

variable [CutOK L]

namespace Degree

variable (D : Degree L)

theorem admissible_cut (hf : F.L1) (x : L) : (cut x).Admissible F := by
  have h := Score.bounded_ind x
  rw [← Score.degree_ind]
  exact Score.admissible_degree h.l2.l1 (h.pairable hf)

theorem lovasz_cut (hf : F.L1) (x : L) :
    (cut x).lovasz F = ↑(F.pair (.ind x)) := by
  have h := Score.bounded_ind x
  rw [← Score.degree_ind, Score.lovasz_degree h.l2.l1 (h.pairable hf), Score.pair_comm]

theorem layer_le_pairLayer (F : Score L) (t : ℝ) :
    D.layer F t ≤ ↑(D.hn.pairLayer F t) := by
  simp only [layer, Score.pairLayer, D.mean_hn, EReal.coe_sub, ← D.coe_total]
  split <;> exact add_le_add (D.le_pair_hn _) le_rfl

theorem admissible_of_pairable (h : D.hn.Pairable F) : D.Admissible F :=
  (Score.pair_by_layer D.hn_l1 h).1.upperIntegrable.mono
    (D.measurable_layer F).aemeasurable (ae_of_all _ (D.layer_le_pairLayer F))

theorem admissible_of_l2 (hD : D.hn.L2) (hF : F.L2) : D.Admissible F :=
  D.admissible_of_pairable (hD.pairable hF)

theorem lovasz_le_pair_of_pairable (h : D.hn.Pairable F) :
    D.lovasz F ≤ ↑(D.hn.pair F) := by
  obtain ⟨hi,he⟩ := Score.pair_by_layer D.hn_l1 h
  rw [he, ← eIntegral_coe hi]
  exact eIntegral_mono (D.layer_le_pairLayer F)

theorem lovasz_le_pair (hD : D.hn.L2) (hF : F.L2) :
    D.lovasz F ≤ ↑(D.hn.pair F) :=
  D.lovasz_le_pair_of_pairable (hD.pairable hF)

theorem lovasz_le_pair_of_bounded (h : F.Bounded) :
    D.lovasz F ≤ ↑(D.hn.pair F) :=
  D.lovasz_le_pair_of_pairable (D.hn_l1.pairable h)

theorem lovasz_eq_pair (h : D.hn.Pairable F) (ht : ∀ t, D.Tight (F.ge t)) :
    D.lovasz F = ↑(D.hn.pair F) := by
  obtain ⟨hi,he⟩ := Score.pair_by_layer D.hn_l1 h
  rw [he, ← eIntegral_coe hi]
  apply eIntegral_congr_ae
  refine .of_forall fun t => ?_
  simp only [layer, Score.pairLayer, D.mean_hn, EReal.coe_sub, ← D.coe_total,
    (ht t).eq_pair_hn]
  split <;> rfl

theorem lovasz_hn (hD : D.hn.L2) : D.lovasz D.hn = ↑(D.hn.pair D.hn) :=
  D.lovasz_eq_pair (hD.pairable hD) fun t => (D.opt_hn_ge t).tight

open Filter Topology

private theorem fatou {μ : Measure ℝ} {B : ℝ} {f : ℝ → ℝ} (hm : Measurable f)
    (hf : ∀ x, 0 ≤ f x)
    (g : ℕ → ℝ → ℝ)
    (h : ∀ n, Integrable (g n) μ ∧ (∀ x, 0 ≤ g n x) ∧ (∫ x, g n x ∂μ) ≤ B)
    (hg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  have hB : 0 ≤ B := (integral_nonneg (h 0).2.1).trans (h 0).2.2
  have hb : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B := by
    simp_rw [← fun x => (ENNReal.tendsto_ofReal (hg x)).liminf_eq]
    refine (lintegral_liminf_le' fun n => (h n).1.aemeasurable.ennreal_ofReal).trans ?_
    rw [← liminf_const (f := atTop (α := ℕ)) (b := ENNReal.ofReal B)]
    refine liminf_le_liminf (.of_forall fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (h n).1 (.of_forall (h n).2.1)]
    exact ENNReal.ofReal_le_ofReal (h n).2.2
  have hi : Integrable f μ :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hf)).mpr
      (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hf)] at hb
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hB).mp hb⟩

private theorem clip_bound {B : ℝ}
    (h : ∀ F : Score L, F.Bounded → D.lovasz F ≤ ↑((F.pair F + B) / 2))
    (n : ℕ) :
    let g (x : ℝ) := max (min x n) (-(n : ℝ)) ^ 2
    Integrable g D.hn.law ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x ∂D.hn.law) ≤ B := by
  let c (x : ℝ) := max (min x n) (-(n : ℝ))
  let F := D.hn ⊓ .constant n ⊔ .constant (-(n : ℝ))
  have hn : -(n : ℝ) ≤ n := neg_le_self (by positivity)
  have hb : F.Bounded :=
    ⟨_,_, le_sup_right, sup_le inf_le_right (Score.constant_mono hn)⟩
  have ht (t : ℝ) : D.Tight (F.ge t) := by
    simp only [F, Score.ge_sup, Score.ge_inf, Score.ge_constant]
    split_ifs <;> simp [D.tight_bot, D.tight_top, (D.opt_hn_ge t).tight]
  have rf : D.hn.grid.Realizes F c :=
    ((D.hn.realizes.inf (D.hn.grid.realizes_constant _)).sup (D.hn.grid.realizes_constant _))
  have hh := h F hb
  rw [D.lovasz_eq_pair (D.hn_l1.pairable hb) ht, EReal.coe_le_coe_iff] at hh
  have ge : F.pair F ≤ D.hn.pair F := by
    rw [rf.pair rf, D.hn.realizes.pair rf]
    refine integral_mono (rf.integrable_mul rf hb.l2 hb.l2)
      (D.hn.realizes.integrable_mul_right rf D.hn_l1 hb) fun x => ?_
    change c x * c x ≤ x * c x
    unfold c
    rcases le_total (n : ℝ) x with hu | hu
    · rw [min_eq_right hu, max_eq_left hn]
      exact mul_le_mul_of_nonneg_right hu (by positivity)
    rw [min_eq_left hu]
    rcases le_total x (-(n : ℝ)) with hl | hl
    · rw [max_eq_right hl]
      exact mul_le_mul_of_nonpos_right hl (neg_nonpos.mpr (by positivity))
    rw [max_eq_left hl]
  dsimp only
  rw [← D.hn.law_grid]
  refine ⟨rf.integrable_sq hb.l2, fun _ => sq_nonneg _, ?_⟩
  change (∫ x, c x ^ 2 ∂_) ≤ _
  simp_rw [pow_two]
  rw [← rf.pair rf]
  linarith

theorem lovasz_le_quadratic (hD : D.hn.L2) (hF : F.L2) :
    D.lovasz F ≤ ↑((F.pair F + D.hn.pair D.hn) / 2) :=
  (D.lovasz_le_pair hD hF).trans (EReal.coe_le_coe_iff.mpr (by
    linarith [sq_nonneg (D.hn.d2 F), Score.d2_sq hD hF]))

theorem quadratic_iff (B : ℝ) :
    (∀ F : Score L, F.Bounded → D.lovasz F ≤ ↑((F.pair F + B) / 2)) ↔
      D.hn.L2 ∧ D.hn.pair D.hn ≤ B := by
  constructor
  · intro h
    rw [Score.L2, Score.pair_self_eq_integral]
    refine fatou (by fun_prop) (fun _ => sq_nonneg _) _ (D.clip_bound h) fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)]
      with n hn
    rw [min_eq_left (le_trans (le_abs_self _) hn),
      max_eq_left (abs_le.mp hn).1]
  · rintro ⟨hD,hB⟩ F hF
    exact (D.lovasz_le_quadratic hD hF.l2).trans (EReal.coe_le_coe_iff.mpr (by linarith))

theorem _root_.OAI.NumberTheory.Langlands.Score.pair_le_product (hF : F.L2) (hG : G.L2) :
    F.pair G ≤ F.d2 0 * G.d2 0 := by
  have h0 : (0 : Score L).L2 := Score.bounded_zero.l2
  have key : (F.d2 0 - G.d2 0)^2 ≤ (F.d2 G)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (F.d2_nonneg G)]
    have hy := Score.d2_triangle hG hF h0
    rw [G.d2_comm F] at hy
    exact abs_sub_le_iff.mpr (by constructor <;> linarith [Score.d2_triangle hF hG h0])
  rw [Score.d2_sq hF hG] at key
  linarith [F.d2_zero_sq,G.d2_zero_sq]

theorem lovasz_le_linear (hD : D.hn.L2) (hF : F.L2) :
    D.lovasz F ≤ ↑(D.hn.d2 0 * F.d2 0) :=
  (D.lovasz_le_pair hD hF).trans (EReal.coe_le_coe_iff.mpr (Score.pair_le_product hD hF))

theorem linear_iff {B : ℝ} (hB : 0 ≤ B) :
    (∀ F : Score L, F.Bounded → D.lovasz F ≤ ↑(B * F.d2 0)) ↔
      D.hn.L2 ∧ D.hn.d2 0 ≤ B := by
  constructor
  · intro h
    rw [← sq_le_sq₀ (Score.d2_nonneg ..) hB, Score.d2_zero_sq, ← quadratic_iff]
    exact fun F hF => (h F hF).trans (EReal.coe_le_coe_iff.mpr (by
      linarith [sq_nonneg (B - F.d2 0), F.d2_zero_sq]))
  · rintro ⟨hD,hd⟩ F hF
    exact (D.lovasz_le_linear hD hF.l2).trans (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_right hd (F.d2_nonneg _)))

theorem l2_hn_add_bound {E : Degree L} (hD : D.hn.L2) (hE : E.hn.L2) :
    (D + E).hn.L2 ∧ (D + E).hn.d2 0 ≤ D.hn.d2 0 + E.hn.d2 0 := by
  refine (linear_iff _ (add_nonneg (Score.d2_nonneg ..) (Score.d2_nonneg ..))).mp fun F hF => ?_
  rw [lovasz_add (D.admissible_of_bounded hF) (E.admissible_of_bounded hF),
    add_mul, EReal.coe_add]
  exact add_le_add (D.lovasz_le_linear hD hF.l2) (E.lovasz_le_linear hE hF.l2)

end Degree
end OAI.NumberTheory.Langlands
