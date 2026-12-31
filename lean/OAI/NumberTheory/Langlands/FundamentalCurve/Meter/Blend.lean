module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Price
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price.PriceAdd
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta

/-!
# Summing meter heights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Meter

open Filter Topology

variable {k L : Type} [Field k] [Ring L] [Algebra k L] {ι : Type} [Fintype ι]

structure Blend (m : Meter k L) (N : ι → Meter k L) : Prop where
  regular : m.Regular
  rat (i) {x} : m.rat x → (N i).rat x
  total {x} : m.rat x → m.height x = ∑ i, (N i).height x
  regular' (i) : (N i).Regular
  carries' (i) : (N i).Carries (N i).height

namespace Blend
variable {m : Meter k L} {N : ι → Meter k L} (h : m.Blend N)
  {B : Type} [CommRing B] [Algebra k B] {r : Reading k L B}
include h

lemma ok (hr : r.OK m) (i) : r.OK (N i) where
  pos := hr.pos
  rat n b := h.rat i (hr.rat n b)
  bound b := by
    obtain ⟨c,hc⟩ := hr.bound b
    refine ⟨c,fun n => le_trans ?_ (hc n)⟩
    rw [h.total (hr.rat n b)]
    exact Finset.single_le_sum (fun j _ =>
      (h.regular' j).height_nonneg (h.rat j (hr.rat n b))) (Finset.mem_univ i)

lemma cost (hr : r.OK m) (b) : r.cost m.height b = ∑ i, r.cost (N i).height b := by
  have := h.carries'
  apply Tendsto.limUnder_eq
  refine (tendsto_finsetSum _ fun i _ => (h.ok hr i).tendsto_cost (N i).height b).congr fun n => ?_
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← h.total (hr.rat n b)]

omit h in
private def lin (a : Trop.Price k B) : Trop k B →+o ℝ :=
  { a.toLinearMap.toAddMonoidHom with monotone' := a.mono }

private lemma prices (hr : r.OK m) :
    r.Prices m.height (lin (∑ i, r.price (N i))) := by
  have := h.regular'
  have := h.carries'
  intro b hb
  change Tendsto _ _ (𝓝 ((∑ i, r.price (N i)) _))
  rw [Trop.Price.sum_apply]
  have t (i) : Tendsto (r.dyadic (N i).height b) atTop
      (𝓝 (r.price (N i) (Trop.pair k b))) := by
    rw [(h.ok hr i).price_eq]
    exact (h.ok hr i).prices_beta _ _ hb
  refine (tendsto_finsetSum _ fun i _ => t i).congr fun _ => ?_
  simp only [Reading.dyadic, div_eq_mul_inv, ← Finset.sum_mul, h.cost hr]

theorem carries : m.Carries m.height where
  nonneg := h.regular.height_nonneg
  le _ := le_rfl
  mul := h.regular.height_mul
  exists_price _ hr := ⟨_,h.prices hr⟩

theorem price (hr : r.OK m) : r.price m = ∑ i, r.price (N i) := by
  have := h.regular
  have := h.carries
  have := h.regular'
  have := h.carries'
  apply Trop.Price.ext
  intro D
  rw [← hr.price_inc, hr.localize.price_eq, Trop.Price.sum_apply,
    (hr.localize.prices_beta _).unique (h.prices hr.localize) hr.manyUnits]
  change (∑ i, r.localize.price (N i)) _ = _
  rw [Trop.Price.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (h.ok hr i).price_inc _

end Blend

end OAI.NumberTheory.Langlands.FundamentalCurve.Meter
