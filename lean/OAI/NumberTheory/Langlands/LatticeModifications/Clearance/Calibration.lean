module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Margin
public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Prices
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Fuel

/-!
# Calibrated price sheets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clearance

variable {Leg : Type} [Fintype Leg]

def panelFactor (Leg : Type) [Fintype Leg] : ℝ :=
  2 * Fintype.card Leg + 1

lemma panelFactor_pos : 0 < panelFactor Leg := add_pos_of_nonneg_of_pos
  (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) zero_lt_one

section
variable {c : ClockData Leg} {D : Domain c}

def Domain.θ (D : Domain c) : ℝ := min 1 D.σ

omit [Fintype Leg] in
lemma Domain.Good.θ_pos (h : D.Good) : 0 < D.θ := lt_min zero_lt_one h.pos

structure PriceSheet.Good (p : PriceSheet D) : Prop where
  domain : D.Good
  pos : 0 < p.gmin
  base : D.μ * D.σ ≤ p.gmin
  fuel (t w) : t ∈ D.K → (∀ i, D.σ ≤ w i) → 1 < p.gmin * c.fuel t w
  buffer : ∃ δ > 0, D.Buffered δ ∧
    1 < p.gmin * (D.σ * δ) ∧
    (2 / D.θ) * 4 * panelFactor Leg ≤ p.gmin * δ

end

namespace Domain

variable {P : PanelData} {n : ℕ} {D : Domain (P.clock n Leg)}

private lemma Good.fuel (h : D.Good) :
    ∃ r > 0, ∀ t ∈ D.K, ∀ w, (∀ i, D.σ ≤ w i) →
      r ≤ (P.clock n Leg).fuel t w := by
  let c := P.clock n Leg
  let u : c.Panel → ℝ := fun _ => D.σ
  have ct : Continuous fun t => c.fuel t u :=
    c.continuous_fuel.comp (continuous_id.prodMk continuous_const)
  obtain ⟨r,lp,hl⟩ := h.compact.exists_forall_le' ct.continuousOn
    (fun _ ht => c.fuel_pos (fun _ => h.pos) (h.basic _ ht).onset_slack_pos)
  refine ⟨r,lp,fun t ht w hw => (hl _ ht).trans ?_⟩
  change c.fuel _ _ ≤ c.fuel _ _
  classical
  unfold ClockData.fuel
  split
  · apply Finset.inf'_mono_fun
    intro i _
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (hw i)
      (c.linkBand_pos ((h.basic _ ht).onset_slack_pos i)).le
  · exact le_rfl

theorem Good.priceSheet (h : D.Good) : ∃ p : PriceSheet D, p.Good := by
  obtain ⟨δ,dp,hd⟩ := h.buffer (fun _ => Nat.zero_lt_succ _)
  obtain ⟨z,zp,hz⟩ := h.fuel
  obtain ⟨g,hg⟩ := exists_gt (max (max (D.μ * D.σ) (1/z))
    (max (1/(D.σ*δ)) (2/D.θ * 4 * panelFactor Leg / δ)))
  simp only [max_lt_iff, div_lt_iff₀ zp, div_lt_iff₀ dp, div_lt_iff₀ (mul_pos h.pos dp)] at hg
  have gp := (mul_pos h.μ_pos h.pos).trans hg.1.1
  exact ⟨⟨g⟩, h, gp, hg.1.1.le,
    fun _ _ ht hw => hg.1.2.trans_le (mul_le_mul_of_nonneg_left (hz _ ht _ hw) gp.le),
    δ, dp, hd, hg.2.1, hg.2.2.le⟩

end Domain

namespace PriceSheet

variable {c : ClockData Leg} {D : Domain c}
variable {p : PriceSheet D} (h : p.Good) {t : TariffCard} (o : p.Offers t)
include h o

lemma Offers.large : D.μ < t.C := by
  apply lt_of_mul_lt_mul_right _ h.domain.pos.le
  refine (h.base.trans o.le).trans_lt ((le_mul_of_one_le_left
    (Rat.cast_nonneg.mpr o.g_pos.le) (by norm_num : (1:ℝ) ≤ 2)).trans_lt o.wide)

end PriceSheet

end OAI.NumberTheory.Langlands.LatticeModifications.Clearance
