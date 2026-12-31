module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.Audit.ClipRay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.Bench

/-!
# Ray teeth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip

open scoped Ac
open Filter
open scoped Topology

open Supply PIT Pillar

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  {h : Holders p} {σ : Type} {O : Orchard σ}

/-- Ordinary mark lock tests. -/
structure Teeth (s : Station I) (x : Qty) (A : I → Tokens) (m : I → Marker)
    (v k : ℚ → Bool → Plate p) (a ε : ℚ) : Prop where
  keep {y} : XP.Live s.F a x y → Ble s p m (fun i => k y false i (A i))
    (fun i => v y false i (A i) ⊔ v 0 true i (A i))
  enter {y w} : XP.Live s.F a x y → XP.Live s.F a x w → y + ε ≤ w →
    Ble s p m (fun i => v w false i (A i)) (fun i => k y false i (A i))
  embed {y w} : XP.Live s.F a x y → XP.Live s.F a x w → y + ε ≤ w →
    Ble s p m (fun i => v w false i (A i) ⊓ v 0 true i (A i)) (fun i => v y true i (A i))
  out {y} : XP.Live s.F a x y → Ble s p m (fun i => k y true i (A i))
    (fun i => v 0 true i (A i))
  back {y} : XP.Live s.F a x y → Ble s p m (fun i => v 0 true i (A i))
    (fun i => k y true i (A i))

namespace Audit

variable (z : Audit s h O)

open Lamp.Shade in
theorem ble {u w : z.Cuts} (t : z.purse.Light u w) : Ble s p z.m u w := by
  have l := Filter.Tendsto.div_const t z.q.W
  rw [zero_div] at l
  apply squeeze_zero' ?_ ?_ l
  · exact .of_forall fun _ => div_nonneg (cost_nonneg ..) (Scale.unit_pos ..).le
  refine .of_forall fun i => ?_
  rw [z.budget, div_div_eq_mul_div, mul_comm _ z.q.W,
    mul_div_assoc, mul_div_cancel_left₀ _ z.pos.ne', div_div_eq_mul_div, cost]
  apply div_le_div_of_nonneg_right _ (Scale.unit_pos ..).le
  rw [mul_comm _ (p i).factor]
  apply mul_le_mul_of_nonneg_left _ (p i).pos.le
  apply (sub_le_self _ ((len _).nonneg _)).trans_eq
  exact loss_inf ..

theorem nominal (i) : z.D z.q.W i = (p i).deep _ := by
  unfold D act bar
  rw [z.tau]
  exact Mor.push_top _

theorem shade (g : Paycheck.Award M) (y : ℚ) (i)
    {n : Lamps M} {S : (p i).Shade (n i)} (t : S.Sound) :
    S.Matches (z.wall g y z.q.W i) ((g.plate n y).cut i (z.A i)) := by
  change S.Matches (z.K g y i ⊔ z.D _ i) _
  rw [z.nominal]
  have r := ((t.matches_top (g.X i y (z.A i))).reduces t).push_p t (g.f i y (z.A i))
  rw [Mor.push_top, Mor.push_top] at r
  have e := r.sup t ((t.matches_deep _).reduces t)
  rw [sup_bot_eq] at e
  exact e.matches_of_deep_le t le_sup_right

variable (g : Paycheck.Award M) (f : ℚ →+ O.Fee)
  (a : ℚ) (x : Qty) (d : ℝ) (R : ℝ → ℝ)

local notation "Lives" => XP.Live s.F a x

variable {z g f a x d R}

theorem Ray.teeth (c : z.Ray g f a x d R)
    {ε : ℚ} {v k : ℚ → Bool → Plate p}
    (sails : ∀ y, v y false = z.q.annual.plate 0 (f y) ∧ v y true = z.q.annual.lo 0 (f y))
    (high : ∀ y, Lives y → ∀ᶠ i in s.U.f, k y false i (z.A i) = z.wall g y z.q.W i)
    (low : ∀ y i, k y true i (z.A i) = (p i).deep _)
    (step : z.q.W ≤ ε * d) : Teeth s x z.A z.m v k a ε := by
  have lo y : (fun i => k y true i (z.A i)) = z.D z.q.W :=
    funext fun i => (low y i).trans (z.nominal i).symm
  have main {y w} (hy : Lives y) (hw : Lives w) (e : y + ε ≤ w) :=
    c.interlock hy hw (step.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_sub_iff_add_le'.mpr e) c.pos.le))
  have t := z.floor z.pos.le
  constructor
  · intro y hy
    rw [(sails y).1, (sails 0).2, map_zero]
    apply z.ble
    exact (Cash.light_of_le ((high y hy).mono fun _ h => h.le)).trans ((c.keep hy).sup t.1)
  · intro y w hy hw e
    rw [(sails w).1]
    exact z.ble ((main hy hw e).1.trans (Cash.light_of_le ((high y hy).mono fun _ h => h.ge)))
  · intro y w hy hw e
    rw [(sails w).1, (sails y).2, (sails 0).2, map_zero]
    exact z.ble (((Cash.Light.refl _).inf t.2).trans (main hy hw e).2)
  · intro y _
    rw [(sails 0).2, map_zero, lo]
    exact z.ble t.1
  · intro y _
    rw [(sails 0).2, map_zero, lo]
    exact z.ble t.2

end Audit
end OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip
