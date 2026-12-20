/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Length

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

lemma small43 (z : Archive) : 0 < Q 4300 ∧ gS.Mod (Q 4300)
    ∧ gS.Mod amplitude ∧ z.main.G.Mod amplitude := by trop only

namespace Region
variable {z : Archive} {a : Flank} (r : Region z a)

lemma allowance_le :
    z.main.G.res (allowance r.slot) ≤ z.main.G.res (Q 4300) * r.base := by
  have d := r.geometry.2.2.1
  have c := (small43 z).2.1.mono (gS_G z)
  have u := r.unit_ok.2.1.mono (pin_G z)
  have b : allowance r.slot ≤ Q 4300 * r.unit := by
    trop -triggers only [d,r.unit_ok,(small43 z).1]
  have m : z.main.G.Mod (allowance r.slot) := by trop -triggers only [d,c,u]
  rw [base,Scale.res',← Scale.res_mul c u]
  exact (Scale.res_le_iff m (c.mul u)).mpr (.of_le b)

variable {o : Output z} {b : Slot → HPrime → z.main.G.R}

lemma junction_bound (j : Junction o b) :
    let total := Scale.sum fun i : z.main.hitIdx r.s hiSlot => b r.slot (ival i)
    0 ≤ total ∧ total ≤ z.main.G.res (Q 4300) * r.base := by
  dsimp only
  have lb : Legal b := j.legal
  rw [z.main.sum_hitIdx _ _ (b r.slot)]
  constructor
  · exact Scale.sumOn_nonneg.{0} _ (by legal) fun _ hp =>
      j.nonneg r.slot_good _ (z.main.hits_has hp)
  · apply le_trans _ ((j.sum r.slot_good).trans r.allowance_le)
    exact Scale.sumOn_le_of_subset.{0} (by legal) (fun _ hp => z.main.hits_has hp)
      (fun _ hp _ => j.nonneg r.slot_good _ hp)

lemma junction_tiny (j : Junction o b) :
    (Scale.sum fun i : z.main.hitIdx r.s hiSlot => b r.slot (ival i))
        / (z.Pool r.s).unit =ₐ[z.main.G.res gS.v] 0 := by
  obtain ⟨p,q⟩ := r.junction_bound j
  have u : 0 < (z.Pool r.s).unit := volumeUnit_pos _
  have c := (small43 z).2.1
  rtrop -triggers only [p,q,u,r.base_tiny,gS_brisk,edge_v (brisk_G z),edge_v (gS_G z),
    gS_G z,c,Scale.res_approx (c.mono (gS_G z))]
end Region

namespace Dawn
open Tally
variable [PlaceAPI] {z : Archive}
variable {o : Output z} {s : Slot}

theorem pool_delta (d : Dawn o) (l : Low s) (u) :
    let lo := z.main.poolLow s hiSlot ((o.Y s).cut u)
    let hi := z.main.poolHigh s hiSlot ((o.Y hiSlot).cut u)
    (lo.leak hi + hi.leak lo) / (z.Pool s).unit =ₐ[z.main.G.res gS.v] 0 := by
  intro lo hi
  obtain ⟨b,j⟩ := d.junction
  have lb : Legal b := j.legal
  have e :
      lo.leak hi + hi.leak lo ≤
        (Scale.sum fun i : z.main.hitIdx s hiSlot => b s (ival i)) +
        (Scale.sum fun i : z.main.hitIdx s hiSlot => b hiSlot (ival i)) := by
    unfold lo hi
    rw [z.main.poolLow_eq,z.main.poolHigh_eq]
    simp (disch := licit) only [Sub.leak_pi]
    focus_sum
    intro i
    have hp := z.main.mem_hits_ival i
    have num : 1 ≺ (HPrime.num (ival i)) ∧ pin.Mod (HPrime.num (ival i)) := by trop only [z.pool_hits_num l hp]
    have h := j.lowHigh (z.lReg l).slot_good (z.hReg l).slot_good
      (HitSide.lo.low_sub ..).le (HitSide.lo.high_sub ..).le
      num.1 num.2 (z.main.hits_pairing hp) u
    exact add_le_add h.1 h.2
  have p : 0 < (z.Pool s).unit := volumeUnit_pos _
  apply AlmostLE.antisymm _ (.of_le (div_nonneg (add_nonneg (Sub.leak_nonneg ..)
      (Sub.leak_nonneg ..)) p.le))
  refine (AlmostLE.of_le (div_le_div_of_nonneg_right e p.le)).trans ?_
  rw [add_div]
  conv_rhs => rw [← add_zero (0 : z.main.G.R)]
  exact ((z.lReg l).junction_tiny j).le.add ((z.hReg l).junction_tiny j).le

theorem pool_d₁ (d : Dawn o) (l : Low s) :
    ((z.main.poolLow s hiSlot).map (o.Y s)).d₁
      ((z.main.poolHigh s hiSlot).map (o.Y hiSlot)) / (z.Pool s).unit
        =ₐ[z.main.G.res gS.v] 0 := by
  layer u
  simp only [CutMap.cut_map]
  rcases le_or_gt u (-amplitude) with h|h
  · left
    rw [(d.boxY s).low h,(d.boxY hiSlot).low h]
    simp
  rcases le_or_gt u amplitude with k|k
  · exact Or.inr ⟨d.pool_delta l _,by rtrop only [h,k]⟩
  left
  rw [(d.boxY s).high k,(d.boxY hiSlot).high k]
  simp

end Dawn
end OAI.NumberTheory.RankCircuits.VF
