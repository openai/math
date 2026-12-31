module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Arena
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Credit
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Part
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Rates
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Mean

/-! Closing the credit account in the ultralimit. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Arena

open CategoryTheory.Langlands
open scoped Classical Topology BigOperators
open Filter

variable {I : Type*} {U : UFrame I} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  {n S α : Type} [Fintype n] [Fintype S] [Fintype α]
  {d : ℕ} {G R : ℝ} {x y : n → ℝ} {z : ℝ}
  (r : Arena C S U d G R x y z)
  (hg : 0 < G) (c : Cells S α)

local notation "σ" => poly d G ^ Fintype.card S

def X (j i) := (r.fast j i).usable (r.b i).w (r.b i).y

def Y (j a i) := (r.slow j i).second c (r.b i).w (r.b i).x a

def J (a i) := (r.whole i).third (c.ensemble n) (r.b i).w a

def Z (j a i) := ((r.whole i).part j).third c (r.b i).w a

def dx (j i) := (r.fast j i).usable (r.b i).w ((r.b i).y + (r.b i).w)

def dy (j i) := (r.slow j i).refrain.loose (r.b i).w ((r.b i).x + (r.b i).w)

lemma ne : ∀ᶠ i in U.f, Nonempty (r.L i) := r.valid.mono fun _ ↦ And.right

lemma dropX (j) : Tendsto (r.dx j) U.f (𝓝 0) := by
  apply (r.fast_bill j).debt.squeeze_zero
  filter_upwards [r.valid, (r.fast_bill j).valid] with i h hx using hx.usable_nonneg h.1.w _

lemma dropY (j) : Tendsto (r.dy j) U.f (𝓝 0) := by
  apply (r.slow_bill j).debt.squeeze_zero
  filter_upwards [r.valid, (r.slow_bill j).envelope.valid] with i h hy using
    hy.refrain.loose_nonneg h.1.w _

lemma limitY (j a) : Capped U (r.Y c j a) (c.mass d a) := by
  apply Capped.of_cap ((r.slow_bill j).rate r.ne c a) r.ne (r.dropY j)
  filter_upwards [r.valid, (r.slow_bill j).envelope.valid] with i h hy using
    ⟨hy.second_nonneg c h.1.w _ _, hy.second_cap c h.1.w h.1.x a⟩

include hg

lemma limitX (j) : Capped U (r.X j) σ := by
  apply Capped.of_cap ((r.fast_bill j).rate r.ne hg.le) r.ne (r.dropX j)
  filter_upwards [r.valid, (r.fast_bill j).valid] with i h hx using
    ⟨hx.usable_nonneg h.1.w _, hx.usable_cap h.1.w h.1.y⟩

variable [Nonempty n]

lemma limitJ (a) : Capped U (r.J c a) (σ * ∏ j, c.mass d (a j)) := by
  have hd := r.whole_bill.debt.squeeze_zero (by
    filter_upwards [r.valid, r.whole_bill.envelope.valid] with i h hz using
      hz.refrain.usable_nonneg h.1.w _)
  have ht : Tuned U d (voices r.q) :=
    fun e _ h ↦ (r.slow_bill e.1).tempered.tuned e.2 h
  rw [← Cells.ensemble_mass]
  apply Capped.of_cap (r.whole_bill.envelope.rate r.ne ht
    ((r.fast_bill (Classical.ofNonempty)).tempered.tuned.swell hg.le) (c.ensemble n) a) r.ne hd
  filter_upwards [r.valid, r.whole_bill.envelope.valid] with i h hz using
    ⟨hz.third_nonneg _ h.1.w a, hz.third_cap _ h.1.w a⟩

lemma totalJ :
    Tendsto (fun i ↦ (r.whole i).refrain.usable (r.b i).w 0)
      U.f (𝓝 (∑ a, U.f.limUnder (r.J c a))) := by
  apply (tendsto_finsetSum _ (fun a _ ↦ (r.limitJ hg c a).tends)).congr'
  filter_upwards [r.whole_bill.envelope.valid] with i hz using hz.third_total _ _

lemma limitZ (j a) : Tendsto (r.Z c j a) U.f (𝓝 (U.f.limUnder (r.Z c j a))) := by
  refine (Capped.of_le (r.totalJ hg c) ?_).tends
  filter_upwards [r.valid, r.whole_bill.envelope.valid] with i h hz
  rw [← Bow.part_refrain _ j, ← (hz.part j).third_total c]
  have hp := (hz.part j).third_nonneg c h.1.w
  exact ⟨hp _, Finset.single_le_sum (fun a _ ↦ hp a) (Finset.mem_univ a)⟩

lemma total (j) :
    ∑ a, U.f.limUnder (r.Z c j a) = ∑ a, U.f.limUnder (r.J c a) := by
  refine tendsto_nhds_unique ?_ (r.totalJ hg c)
  apply (tendsto_finsetSum _ (fun a _ ↦ r.limitZ hg c j a)).congr'
  filter_upwards [r.whole_bill.envelope.valid] with i hz
  simp only [Z, (hz.part j).third_total, Bow.part_refrain]

lemma weighted (j) :
    ∑ a, c.w a * U.f.limUnder (r.Z c j a) ≤
      ∑ a, c.w (a j) * U.f.limUnder (r.J c a) := by
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun a _ ↦ (r.limitZ hg c j a).const_mul _)
    (tendsto_finsetSum _ fun a _ ↦ (r.limitJ hg c a).tends.const_mul _)
  filter_upwards [r.valid, r.whole_bill.envelope.valid] with i h hz using hz.part_weighted c j h.1.w

variable [∀ i, Subsingleton (Eval (C i))]

lemma charge (j a) :
    σ * U.f.limUnder (r.Y c j a) + c.mass d a * U.f.limUnder (r.X j) ≤
      U.f.limUnder (r.Z c j a) + σ * c.mass d a := by
  have hx := (r.fast_bill j).rate r.ne hg.le
  have hy := (r.slow_bill j).rate r.ne c a
  obtain ⟨M, _, hM⟩ := hx.bound
  have hl := ((r.limitY c j a).tends.const_mul σ).add
    (((r.limitX hg j).tends.sub (r.dropX j)).const_mul (c.mass d a))
  rw [sub_zero] at hl
  have hu := ((r.limitZ hg c j a).add ((hx.mul hy).mean r.ne)).add
    ((r.dropY j).const_mul (M + σ))
  rw [mul_zero, add_zero] at hu
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [r.valid, (r.fast_bill j).valid, (r.slow_bill j).envelope.valid,
    r.whole_bill.envelope.valid, r.echo j, hM] with i h hx hy hz he hm
  obtain ⟨hu, f, hf, hp⟩ := he
  exact mean_spill h.1 hx hy (hz.part j) hu f hf hp c a (pow_pos (poly_pos d hg.le) _).le
    (c.mass_nonneg d a) (fun l ↦ (le_max_left _ σ).trans ((le_abs_self _).trans (hm l)))

include r

public theorem credit : Nonempty (Credit c d G R x y z) := by
  have hσ : 0 < σ := pow_pos (poly_pos d hg.le) _
  refine ⟨⟨fun j ↦ U.f.limUnder (r.X j) / σ,
    fun j a ↦ U.f.limUnder (r.Y c j a),
    fun j a ↦ U.f.limUnder (r.Z c j a) / σ,
    fun a ↦ U.f.limUnder (r.J c a) / σ,
    ?_, fun j a ↦ (r.limitY c j a).cap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    obtain ⟨hx, hx'⟩ := (r.limitX hg j).cap
    exact ⟨div_nonneg hx hσ.le, (div_le_one hσ).mpr hx'⟩
  · intro a
    obtain ⟨hj, hj'⟩ := (r.limitJ hg c a).cap
    exact ⟨div_nonneg hj hσ.le, (div_le_iff₀' hσ).mpr hj'⟩
  · intro j
    rw [factor, mul_assoc, mul_div_cancel₀ _ hσ.ne']
    exact (r.fast_bill j).reaches.le tendsto_const_nhds ((r.limitX hg j).tends.const_mul _)
  · rw [← Finset.sum_div, factor, mul_assoc, mul_div_cancel₀ _ hσ.ne']
    exact r.whole_bill.gives.le ((r.totalJ hg c).const_mul _) tendsto_const_nhds
  · intro j
    obtain ⟨t, p, ht, hv, hb, hp, h⟩ := (r.slow_bill j).reaches
    refine ⟨t, p, ht.volume, hv, hb, hp, fun a ha ↦ (h (c.before_nonneg a) ha).le
      tendsto_const_nhds (Tendsto.const_mul _ ?_)⟩
    apply (r.limitY c j a).tends.congr
    exact fun _ ↦ Bow.second_eq ..
  · intro j a
    rw [div_sub_one hσ.ne', ← mul_div_assoc, le_div_iff₀ hσ, add_mul,
      div_mul_cancel₀ _ hσ.ne']
    linarith only [r.charge hg c j a]
  · intro j
    simp only [← Finset.sum_div, r.total hg c j]
  · intro j
    simp only [← mul_div_assoc, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (r.weighted hg c j) hσ.le

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Arena
