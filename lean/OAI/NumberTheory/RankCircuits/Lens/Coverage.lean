module
public import OAI.NumberTheory.RankCircuits.Lens.Tiles
public import OAI.NumberTheory.RankCircuits.Lens.Weight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096

namespace HitSide
variable (n : HitSide) (L H : Slot)

/-- Boundary margin in wide coordinates. -/
@[internal,trop_unfold] def rim : ℝˢ :=
  4 * (n.wide L H).a * (n.nar L H).ell

@[internal,trop_unfold] abbrev fog : ℝˢ :=
  HitWeight.err (hitRatio L H) (n.nar L H).ell

private theorem search (q : ℝˢ) (qa : (n.wide L H).a ≤ q) (qb : q ≤ (n.wide L H).b) :
    ∃ x y, HitWeight.Search (hitRatio L H) (n.nar L H).ell x y ∧
    ∀ p : HPrime, x ≤ p.num ∧ p.num ≤ y ↔
      n.send p (n.nar L H).a ≤ q ∧ q ≤ n.send p (n.nar L H).b := by
  have q0 : 0 < q := by trop
  cases n
  · simp only [send,pick_lo]
    rw [lo_wide] at qa qb
    refine ⟨q/L.b,q/L.a,⟨by trop,L.ell_pos.le,?_,?_,?_,?_⟩,?_⟩
    · cash [L.b_le,L.a_pos,L.b_pos] unfold [hitRatio]
    · cash [H.b_le,L.a_pos] unfold [hitRatio]
    · cash [L.rel_width,L.a_pos,L.b_pos, q/L.b*L.a*L.ell]
    · cash [L.rel_width,L.a_pos,L.b_pos, q/L.a*L.b*L.ell]
    · intro p; rw [div_le_iff₀ L.b_pos,le_div_iff₀ L.a_pos,and_comm]
  · simp only [send,pick_hi]
    rw [hi_wide] at qa qb
    refine ⟨H.a/q,H.b/q,⟨by trop,H.ell_pos.le,?_,?_,?_,?_⟩,?_⟩
    · cash [L.b_le,L.a_pos,H.a_pos] unfold [hitRatio]
    · cash [H.b_le,L.a_pos,H.a_pos] unfold [hitRatio]
    · cash [H.rel_width]
    · cash [H.rel_width]
    · intro p
      rw [div_le_iff₀ q0,le_div_iff₀ q0,div_le_iff₀ p.num_pos,le_div_iff₀ p.num_pos,
        mul_comm q]


private theorem send_width (p : HPrime)
    (h : n.send p (n.nar L H).a ≤ (n.wide L H).b) :
    n.send p (n.nar L H).b - n.send p (n.nar L H).a ≤ n.rim L H := by
  have gen (S W : Slot) (k : ℝˢ) (p : 0 < k) (h : k*S.a ≤ W.b) :
      k*S.b-k*S.a ≤ 4*W.a*S.ell := by
    cash [S.rel_width,S.b_le,S.ell_pos,W.b_le,4*W.a-k*S.b]
  cases n
  · exact gen L H p.num p.num_pos h
  · simp only [send,rim,nar,wide,pick_hi,flip_hi,pick_lo,div_eq_inv_mul] at h ⊢
    exact gen H L _ (by trop) h

variable {n L H} {S : HFinset hPrimes} {p : HPrime}

theorem Eligible.tile_width (e : n.Eligible L H p) :
    (n.tile L H p).b - (n.tile L H p).a ≤ n.rim L H := by
  rw [e.tile.2,e.tile.1]
  apply send_width
  rw [← e.tile.1]
  exact le_trans (Slot.lt _).le (n.tile_sub ..).2.1


namespace Stencil
variable (st : n.Stencil L H S)
include st

theorem coverage {l r : ℝˢ} (cell : (n.wide L H).Cell l r)
    (q : ℝˢ) (qa : (n.wide L H).a ≤ q) (qb : q ≤ (n.wide L H).b) :
    let w := hsumOn (n.across L H (n.inside L H S l r) q) hitWeight
    w ≤ (n.nar L H).ell + n.fog L H ∧
    (l + n.rim L H ≤ q → q ≤ r - n.rim L H →
      (n.nar L H).ell - n.fog L H ≤ w) := by
  obtain ⟨x,y,g,h⟩ := search n L H q qa qb
  let A := n.across L H (n.inside L H S l r) q
  have within (p : HPrime) (hp : p ∈ A) : x ≤ p.num ∧ p.num ≤ y := by
    obtain ⟨pi,l,u⟩ := mem_across.mp hp
    have e := st.hit (mem_inside.mp pi).1
    rw [h,← e.tile.1,← e.tile.2]
    exact ⟨l,u⟩
  refine ⟨HitWeight.upper st.pnt st.inf g A within, fun lq qr =>
    HitWeight.lower st.pnt st.inf g A within _ st.few ?_⟩
  intro p px py clean
  obtain ⟨a,b⟩ := (h p).mp ⟨px,py⟩
  have w := send_width n L H p (a.trans qb)
  have a' : l ≤ n.send p (n.nar L H).a := by cash
  have b' : n.send p (n.nar L H).b ≤ r := by cash
  have e := (n.eligible_iff L H p).mpr ⟨cell.1.trans a', b'.trans cell.2.2⟩
  have ps : p ∈ S := by
    by_contra miss
    exact clean (HFinset.mem_sdiff.mpr ⟨mem_eligible.mpr e,miss⟩)
  rw [mem_across,mem_inside,e.tile.1,e.tile.2]
  exact ⟨⟨ps,a',b'⟩,a,b⟩

omit st in
theorem fog_bound (n : HitSide) (L H : Slot) :
    n.fog L H ≼ (n.nar L H).ell * n.error L H := by trop

theorem across_weight (q : ℝˢ) :
    hsumOn (n.across L H S q) hitWeight ≼ (n.nar L H).ell := by
  by_cases h : ∃ p : HPrime, p ∈ n.across L H S q
  · obtain ⟨p,h⟩ := h
    obtain ⟨_,a,b⟩ := mem_across.mp h
    have sub := n.tile_sub L H p
    have u := (st.coverage (Slot.full _) q (sub.1.trans a) (b.trans sub.2.1)).1
    rw [inside_full] at u
    have : 0 ≤ hsumOn (n.across L H S q) hitWeight := by
      generalize n.across L H S q = B
      have hp : ∀ p, 0 ≤ hitWeight p := fun _ => by trop
      standardize with hp
      rw [FMeasure.eval_count]
      exact Finset.sum_nonneg fun p _ => hp p
    trop [st.small,fog_bound n L H]
  · have : hsumOn (n.across L H S q) hitWeight = 0 := by
      generalize n.across L H S q = B at h ⊢
      standardize with h
      rw [FMeasure.eval_count]
      exact Finset.sum_eq_zero fun p hp => (h ⟨p,hp⟩).elim
    trop

end Stencil
end HitSide
end OAI.NumberTheory.RankCircuits.Square
