module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Market
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.AX
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
import OAI.NumberTheory.Langlands.FuelProfit

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


variable {L : Type} [CompleteLattice L] [Ranked L] (c : Chart L (Fin 2))

def ledger : Book where
  mean U := c.d U ⊤
  call U := rawProfit c.reg (c.d U)
  mass := rk (⊤ : L)

namespace Ledger

variable [CutOK L] {U : Test₂}

lemma valid (hu : U ∈ ST.K) : Valid (ledger c) U :=
  let h := c.raw hu
  ⟨⟨h.continuous_profit,h.profit_nonneg,h.profit_anti⟩,
   ⟨h.continuous_put.comp continuous_neg,fun _ => h.put_nonneg _,
    fun _ _ e => h.put_mono (neg_le_neg e)⟩⟩

-- Argument of Ranked.EnergyProfit.energy_split
lemma value (hu : U ∈ ST.K) : c.w U = liquid ((ledger c).bill U) := by
  have v := valid c hu
  rw [show liquid ((ledger c).bill U) = _ from v.up.liquid_add v.down,
    Chart.w, fuel, liquid, liquid,
    ← lintegral_add_compl _ (measurableSet_Ioi (a := (0:ℝ))), compl_Ioi, ← mul_add]
  congr 1
  congr 1
  · exact setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [IsRaw.kernel_pos ht]
      rfl
  · have p : Neg.neg ⁻¹' Iic (0:ℝ) = Ici 0 := by ext; simp
    have m : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      ⟨measurable_neg, by simpa using Real.map_volume_mul_left (show (-1:ℝ) ≠ 0 by norm_num)⟩
    rw [← m.setLIntegral_comp_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding, p,restrict_Ioi_eq_restrict_Ici]
    exact setLIntegral_congr_fun measurableSet_Ici fun t ht => by
      rw [IsRaw.kernel_neg (neg_nonpos.mpr ht)]
      rfl

lemma room (hu : U ∈ ST.K) (fin : c.w U ≠ ∞) {p} (hp : 0 ≤ p) :
    tranche ((ledger c).bill U) p ≤ (c.w U).toReal := by
  rw [value c hu] at *
  exact (valid c hu).bill.finite_ceiling fin hp

lemma bridge {σ} {t} (ht : 0 ≤ t) :
    (ledger c).down (A σ) t ≤
      (ledger c).down (B σ) (t/2) + ST.δ * (ledger c).bill (x σ+dummy) t := by
  have hd := ST.δ_bound.1.le
  have av := (valid c (interior_subset (ST.a σ))).down.nn t
  apply le_trans (le_add_of_nonneg_right (mul_nonneg hd av))
  rw [← one_add_mul, ← le_div_iff₀' (show 0 < 1+ST.δ by linarith)]
  unfold Book.down Book.bill Book.put ledger
  dsimp only
  rw [sub_le_iff_le_add]
  apply (c.raw (interior_subset (ST.a σ))).profit_le
  intro z hz
  rw [← sub_le_iff_le_add,le_div_iff₀' (show 0 < 1+ST.δ by linarith)]
  have b := (c.raw (interior_subset (ST.b σ))).net_le hz (-(t/2))
  have r := c.raw (ST.x0 σ)
  have e w : (1+ST.δ)*c.d (A σ) w =
      c.d (B σ) w + ST.δ*c.d (x σ+dummy) w := by
    simp [ST.b_eq,A,Chart.d]
    ring
  linarith [e z,e ⊤, mul_le_mul_of_nonneg_left (r.net_le hz (-t)) hd,
    mul_nonneg hd (r.profit_nonneg t),
    mul_le_mul_of_nonneg_left (rk_mono (le_top (a := z))) ht]

end Ledger
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
