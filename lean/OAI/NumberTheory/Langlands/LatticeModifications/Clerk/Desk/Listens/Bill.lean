module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearCharges
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shift

/-!
# Era bills at a Wheel desk

The validity condition implies bounded era costs and
actual convergence to the bill. Vertical translations
at constant slope.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter PIT Supply Custodian
open scoped Topology Ac

variable {I : Type} {M : Machine I} {p : Lamps M}

namespace Desk

variable {U : UFrame I} {h : Holders p} {S : Type*} {d : Desk U h S}
  {x : Client M} {m : ℝ} {a b : S → ℝ}


namespace Listens

open Epic.Crate

variable (z : d.Listens x m)
include z

lemma nonneg : 0 ≤ m := by
  apply ge_of_tendsto z.income
  filter_upwards [(d.coin x).pos] with i hi
  exact div_nonneg (mul_nonneg ((M.bench i).rank_nonneg _) hi.le) (h i).pos.le

lemma cost_zero : ∀ᶠ i in U.f, d.cost x 0 i = 0 := by
  filter_upwards [z.uses.deep 0 le_rfl,z.uses.fiscal] with i hd hf
  obtain ⟨r,hr⟩ := hf
  exact (hr.special.value hd).trans (zero_mul _)

lemma cost_mono (ha : SmallFee a) (hb : SmallFee b) (hab : a ≤ b) :
    d.cost x a ≤ᶠ[U.f] d.cost x b := by
  filter_upwards [z.uses.room ha,z.uses.room hb,z.uses.fiscal] with i hi hj hf
  obtain ⟨r,hr⟩ := hf
  have k := penalty_nonneg hr.special.healthy hi hj
  rw [penalty, sup_eq_right.mpr hab] at k
  exact sub_nonneg.mp k

lemma cost_tendsto (ha : SmallFee a) :
    Tendsto (d.cost x a) U.f (𝓝 (d.bill x a)) := by
  obtain ⟨C, hC⟩ := z.budget
  obtain ⟨k,hk,h⟩ := ha.bound
  have hmem : Set.Icc 0 (k*C) ∈ U.ultra.map (d.cost x a) := by
    change ∀ᶠ i in U.f, d.cost x a i ∈ _
    filter_upwards [z.cost_zero, z.cost_mono .zero ha ha.nonneg,
      z.cost_mono ha (.const hk) h, hC, z.uses.deep k hk]
      with i h0 h1 h2 h3 h4
    obtain ⟨r,hr,hf⟩ := h3
    exact ⟨h0.ge.trans h1,
      h2.trans ((hf.special.value h4).le.trans (mul_le_mul_of_nonneg_left hr hk))⟩
  obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
  have t : Tendsto (d.cost x a) U.f (𝓝 y) := hy
  rwa [bill, t.limUnder_eq]

lemma bill_zero : d.bill x 0 = 0 :=
  tendsto_nhds_unique (z.cost_tendsto .zero)
    (tendsto_const_nhds.congr' (z.cost_zero.mono fun _ => Eq.symm))

lemma bill_mono (ha : SmallFee a) (hb : SmallFee b) (hab : a ≤ b) :
    d.bill x a ≤ d.bill x b :=
  le_of_tendsto_of_tendsto (z.cost_tendsto ha) (z.cost_tendsto hb)
    (z.cost_mono ha hb hab)

lemma bill_shift (ha : SmallFee a) {k : ℝ} (hk : 0 ≤ k) :
    d.bill x (fun s => a s + k) = d.bill x a + k * d.bill x 1 := by
  have hb : SmallFee (fun s => a s + k) := ha.add (.const hk)
  refine tendsto_nhds_unique (z.cost_tendsto hb)
    (((z.cost_tendsto ha).add ((z.cost_tendsto (.const zero_le_one)).const_mul k)).congr' ?_)
  filter_upwards [z.uses.room ha,z.uses.room hb,z.uses.fiscal,z.uses.deep k hk,
    z.uses.deep 1 zero_le_one] with i h1 h2 h3 h4 h5
  obtain ⟨r,hr⟩ := h3
  have : d.cost x (fun _ => 1) i = r := (hr.special.value h5).trans (one_mul _)
  rw [this]
  exact (hr.special.value_shift h1 h4 h2).symm

lemma bill_const {k : ℝ} (hk : 0 ≤ k) :
    d.bill x (fun _ => k) = k * d.bill x 1 := by
  simpa only [Pi.zero_apply, zero_add, z.bill_zero] using z.bill_shift .zero hk

end Listens
end Desk
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
