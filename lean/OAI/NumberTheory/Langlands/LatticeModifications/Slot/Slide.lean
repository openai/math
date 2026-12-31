module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.SlideAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Glimpse
import OAI.NumberTheory.Langlands.Cyc.Chamber.Compare
import OAI.NumberTheory.Langlands.Cyc.Contact

/-!
# Comparing center and far gaps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands

open scoped Ac
open Filter BLine Cyc

variable {p : ℕ} [Fact p.Prime]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}] [LocalCore C] [SemTensor C] [TailTensor C]
variable [Subsingleton (Eval C)]

local notation "o" => base p 0

theorem slideAPI [PotentialLaw p] : SlideAPI p C := by
  intro V d y hy ε he
  let η := ε / 7
  have hp : 0 < η := by unfold η; positivity
  have heq : ε = 7*η := by unfold η; ring
  obtain ⟨g, hg⟩ := hy η hp
  let m := g.amp
  have hm : 0 < m := g.pos
  obtain ⟨D₀, _, jump⟩ := hg.jump _ (mul_pos hp hm)
  filter_upwards [hg.lower hp, eventually_gt_atTop 0] with T hlo hT
  intro W resp fee hlift
  obtain ⟨D, ⟨⟨B, run⟩, hD⟩, big⟩ := ((hlift g).and (eventually_gt_atTop 0) |>.and
    (eventually_ge_atTop D₀)).exists
  let k := gap W (genRed T (y 0)) / T
  let bad (j : ℤ) :=
    ¬ ∃ h ≥ T, ∃ W' : Sb (win h V), resp j h W' ∧
      k ≤ gap W' (genRed h (y j)) / h + 2*fee + ε
  by_contra hn
  have freq : ∃ᶠ j in atTop, bad j := not_eventually.mp hn
  let target := base p '' {j | bad j}
  have high (r) : ∃ z ∈ target, r < v z := by
    obtain ⟨j, hj, hj'⟩ := (freq.and_eventually
      ((tendsto_v_base p).eventually (eventually_gt_atTop r))).exists
    exact ⟨base p j, ⟨j,hj,rfl⟩, hj'⟩
  let r := rk (g.union o)
  let bound (e : ℝ) := r + (k - fee - e)*m
  have hab : bound (5*η)*T < bound (3*η)*T := by
    apply mul_lt_mul_of_pos_right _ hT
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by linarith only [hp]) hm) r

  apply hab.not_ge
  refine Chamber.barrier (good_base p 0) high hT hD _ B _ ?_
  intro δ _ H
  obtain ⟨f, hf, ctr, up⟩ := run _ _ H
  refine ⟨_, hf, ?_, fun z hz => ⟨(up z hz).1, ?_⟩⟩
  · have hk : k*T = gap W (genRed T (y 0)) := div_mul_cancel₀ _ hT.ne'
    specialize hlo W
    rw [← hk] at hlo
    unfold bound r m
    linear_combination hlo + ctr
  rintro tall deep _ ⟨j, hj, rfl⟩ _ contact
  let t := H.width (pt z)
  have ht : 0 < t := hT.trans_le tall
  obtain ⟨U, hu, hi⟩ := (up z hz).2 j tall deep contact
  have feeLow : gap U (genRed t (y j)) ≤ (k - 2*fee - 7*η) * t := by
    rw [← div_le_iff₀ ht]
    by_contra! h
    exact hj ⟨t, tall, U, hu, by linarith only [h, heq]⟩
  have far := (hg.upper j ht U).trans
    (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right feeLow hm.le) le_rfl))

  obtain ⟨b, bp, hb⟩ := H.banded
  have good := ((pt_mem_band bp.le).mp (hb hz)).1
  have est := jump j z good t ht
    (contact.mono (mul_le_mul_of_nonneg_right big ht.le))
  refine hi.trans ((add_le_add ((g.cost_shift ..).trans (add_le_add far est)) le_rfl).trans ?_)
  apply le_of_eq
  unfold bound m t r
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
