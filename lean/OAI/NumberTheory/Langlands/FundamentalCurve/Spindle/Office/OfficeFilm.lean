module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficeRetail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.LawHeat
public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.DegreeFuel

/-!
# Heat profiles
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open MeasureTheory
open scoped ENNReal
namespace Office

variable {L : Type*} [CompleteLattice L] [Ranked L]

structure Film (p : Office L) (μ : Measure ℝ) : Prop where
  size : μ Set.univ = ENNReal.ofReal (rk (⊤ : L))
  integrable : Integrable (fun x => x) μ
  total : ∫ x, x ∂μ = p.d ⊤
  price : p.fuel' = temp μ 0

variable {p : Office L} {μ : Measure ℝ}

lemma Link.film {K : Type*} [CompleteLattice K] [Ranked K] {q : Office K} {f}
    (h : p.Link q f) (ht : p.reg ⊤) : p.Film μ ↔ q.Film μ := by
  have ft : f ⊤ = ⊤ := map_top h.iso
  constructor
  · intro g
    refine ⟨?_,g.integrable,?_,?_⟩
    · rw [← ft,h.rk',g.size]
    · rw [← ft,h.fee _ ht,g.total]
    · rw [h.fuel ht,g.price]
  · intro g
    refine ⟨?_,g.integrable,?_,?_⟩
    · rw [← h.rk',ft,g.size]
    · rw [← h.fee _ ht,ft,g.total]
    · rw [← h.fuel ht,g.price]

variable [CutOK L]

lemma Sells.film {D} (h : p.Sells D) : p.Film D.hn.law := by
  refine (h.link.film h.top).mpr ⟨?_, D.hn_l1,D.mean_hn,?_⟩
  · rw [← D.hn.law_real_univ, ofReal_measureReal]
  · change fuel D.rawP D.rawD = _
    rw [← D.energy_eq_fuel]
    simp [Degree.energy,temp]

namespace Film

omit [CutOK L] in
lemma finite (h : p.Film μ) : IsFiniteMeasure μ :=
  ⟨by rw [h.size]; exact ENNReal.ofReal_lt_top⟩

lemma center (h : p.Film μ) {a} (ht : (p.shift a).d ⊤ = 0) :
    AtCenter μ a := by
  let := h.finite
  refine ⟨h.integrable.sub (integrable_const _),?_⟩
  rw [integral_sub h.integrable (integrable_const _),h.total,integral_const,
    measureReal_def,h.size,ENNReal.toReal_ofReal (rk_nonneg _),smul_eq_mul,mul_comm]
  exact ht

lemma centered (h : p.Film μ) {a} (hg : (p.shift a).Raw) (ht : (p.shift a).d ⊤ = 0) :
    (p.shift a).fuel' = temp μ a := by
  have f : p.fuel' = (p.shift a).fuel' + ENNReal.ofReal (a^2 * rk (⊤ : L)) :=
    fuel_add hg ht a p.d (by simp [shift])
  rw [h.price,temp_shift (h.center ht) 0,sub_zero,h.size,
    ← ENNReal.ofReal_mul (sq_nonneg _)] at f
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp f.symm


lemma at_other (h : p.Film μ) {a} (hg : (p.shift a).Raw) (ht : (p.shift a).d ⊤ = 0)
    (b : ℝ) (e : rk (⊤ : L) ≠ 0 → a = b) : (p.shift a).fuel' = temp μ b := by
  rw [h.centered hg ht,temp_shift (h.center ht) b,h.size]
  by_cases z : rk (⊤ : L) = 0
  · simp [z]
  · simp [e z]

end Film

end Office

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
