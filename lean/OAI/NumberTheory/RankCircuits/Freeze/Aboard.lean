module

public import OAI.NumberTheory.RankCircuits.Freeze.Harbor
public import OAI.NumberTheory.RankCircuits.Marker.Passage
public import OAI.NumberTheory.RankCircuits.Marker.Variation
public import OAI.NumberTheory.RankCircuits.Ramp.Sum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Sync

variable {E : EC.Env} {k : ℕˢ} {x y : Harbor E} {s t : Move}

def Aboard (k : ℕˢ) (x : Harbor E) (s : Move) : Prop :=
  ∃ g : Pilot E, arrive E g = x ∧ Realizes s (wide (hoist E k g))

theorem aboard_sail {g : Pilot E} (h : Fair E g) : Aboard k (arrive E g) (sail E k g) :=
  ⟨g,rfl,realizes_sail E k h⟩

theorem aboard_one : Aboard k (std (1 : SPD (Port E))) 1 := by
  refine ⟨1, by standardize; simp, ?_⟩
  rw [hoist_one,wide_one]; exact Realizes.one

@[internal] def ply (k : ℕˢ) (x : Harbor E) : Move := sail E k (scout E x)

theorem aboard_ply (h : NS x) : Aboard k x (ply k x) :=
  ⟨_,scout_spec E x,realizes_sail E k (scout_fair E h)⟩


variable (k)
variable {d : Lights E}

theorem balance_variation (h : hvnorm d ≼ 1) :
    variation (balance E k d) ≼ 1 := by
  have e : variation (balance E k d) ≤
      std (Fintype.card (Port E):ℝ) * hvnorm d + |htotal d| := by
    have v := entry_le_hvnorm d
    standardize with v
    rw [Berth.abs_balance]
    gcongr
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => v i)
  trop [variation_nonneg (balance E k d), total_light_bound E d]

theorem balance_ok (ok : RetireOK k) (h : hvnorm d ≼ 1) :
    ScoreOK k scoreBudget (balance E k d) := by
  refine ⟨?_,balance_total ..,fun i hi => balance_out E k d (mt (zone_pool E k ok i) hi),
    fun i => (entry_le_variation ..).trans (by trop [balance_variation k h])⟩
  have e : voice (balance E k d) ≤ hcard (ISub (zone E k)) := by
    have a : ∀ i, i ∉ zone E k → balance E k d i = 0 := fun _ => balance_out E k d
    standardize with a
    exact Nat.cast_le.mpr (Nat.card_le_card_of_injective _
      (Subtype.map_injective (fun i hi => by_contra fun z => hi (a i z)) Function.injective_id))
  trop [zone_small E k]

theorem balance_lap (h : hvnorm d ≼ 1) (f : Ramp.Profile) :
    f.sum (balance E k d) - f.speed2 * hvnorm d ^ 2 ≺ (U ^ 1887)⁻¹ := by
  have a : f.sum (balance E k d) - f.speed2 * hvnorm (balance E k d) ^ 2 ≺ (U ^ 1887)⁻¹ := by
    trop [balance_cost E k d h,f.sum_upper (balance E k d),f.sum_quartic (balance E k d)]
  rw [← sub_add_sub_cancel (f.sum _) (f.speed2 * hvnorm (balance E k d) ^ 2),← mul_sub]
  trop [balance_cost E k d h,f.normalized]

variable {k}

theorem Aboard.pass (ps : Aboard k x s) (pt : Aboard k y t) (ok : RetireOK k)
    (near : hdist x y ≼ 1) :
    ∃ w : ScoreVec, Passage k s t w ∧ variation w ≼ 1 ∧
      ∀ f : Ramp.Profile, f.sum w - f.speed2 * hdist x y ^ 2 ≺ (U ^ 1887)⁻¹ := by
  obtain ⟨g,d,rfl,rfl⟩ := exists_pair E x y
  rw [arrive_dist] at near ⊢
  refine ⟨balance E k d,?_,balance_variation k near,balance_lap k near⟩
  obtain ⟨a,ea,ra⟩ := ps
  obtain ⟨b,eb,rb⟩ := pt
  refine ⟨balance_ok k ok near,_,_,turn_hoist E k (arrive_turn E ea),fixedOff_pool E k ok _,
    turn_hoist E k (arrive_turn E eb.symm),fixedOff_pool E k ok _,?_⟩
  rw [← hoist_dil,← hoist_mul,← hoist_mul,
    show a⁻¹*g*dil d*((g*dil d)⁻¹*b) = a⁻¹*b by rw [mul_assoc a⁻¹,mul_assoc,mul_inv_cancel_left],
    hoist_mul,hoist_inv,wide_mul,wide_inv]
  exact ra.inv.mul rb
theorem Aboard.zero_pass (ps : Aboard k x s) (pt : Aboard k x t) (ok : RetireOK k) :
    Passage k s t 0 := by
  obtain ⟨a,ea,ra⟩ := ps
  obtain ⟨b,eb,rb⟩ := pt
  refine ⟨score_zero k (by trop),_,1,turn_hoist E k (arrive_turn E (ea.trans eb.symm)),
    fixedOff_pool E k ok _,turn_one,fixedOff_one _,?_⟩
  rw [dil_zero,mul_one,mul_one,hoist_mul,hoist_inv,wide_mul,wide_inv]
  exact ra.inv.mul rb

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
