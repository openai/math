module

public import OAI.NumberTheory.ShaFiniteness.Initial.Area.Book
public import OAI.NumberTheory.ShaFiniteness.FS.Bite

/-!
# Budget at large time
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Area

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D} [TapeTheory]

namespace Trial
open WC

variable (T : Trial S)

abbrev rebate : ℝ := S.tape.deg T.B ⊤

lemma mass_bound {W} (hw : 0 ≤ W + T.rebate) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in T.low W, s.val.a * (T.charged s W).mass ≤
      (W + T.rebate + ε) * s.val.width := by
  obtain ⟨C,_,upper⟩ := T.showData.upper
  have h := (needle_t_sq T.showData.all W).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds hε)] with s hs
  rw [← mul_div_assoc, div_le_iff₀ s.val.width_pos] at hs
  have hν : s.val.a * s.val.nu ≤ s.val.width := by
    have hr := s.val.rate_le_inv_a
    rwa [OAI.NumberTheory.RankCircuits.Square.Stamp.rate,div_le_iff₀ s.val.width_pos,
      ← div_eq_inv_mul, le_div_iff₀' s.val.pos] at hr
  have hu := mul_le_mul_of_nonneg_left (upper s W) s.val.pos.le
  rw [mul_add,mul_div_cancel₀ _ s.val.pos.ne'] at hu
  rw [T.ready.toCurrent.mass_charged]
  unfold rebate at *
  linarith only [hu,mul_le_mul_of_nonneg_left hν hw,hs]

lemma cap_cash {t} (ht : 0 ≤ t) (hc : T.B.cost < t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ W in atTop, ∀ᶠ s in T.low W, ∀ X, (T.charged s W).Good X →
      T.cash W t s X ≤ (t + T.rebate + ε) * s.val.width := by
  filter_upwards [eventually_ge_atTop (t+T.mu), eventually_ge_atTop (-T.rebate)] with W hw hW
  filter_upwards [T.mass_bound (neg_le_iff_add_nonneg.mp hW) (half_pos hε),
    T.update ht hw (half_pos hε),
    (needle_width T.showData.all W).eventually (ge_mem_nhds (sub_pos.mpr hc))]
    with s hm hu hs X hx
  obtain ⟨Z,_,hz,k⟩ := hu X hx
  have htW : t ≤ W := le_trans (le_add_of_nonneg_right T.test.val.width_pos.le) hw
  rw [T.pool_final htW _ (le_sub_iff_add_le.mp hs)] at hz
  apply k.trans
  rw [top_le_iff.mp hz,cash, Bundle.price_top,
    show len (⊤ : (S.slot s).obj.Cut) = s.val.width from S.slot_vol s]
  linarith only [hm]

lemma cap :
    ∀ᶠ t in atTop, ∀ x, T.Book t x → x ≤ t + T.rebate := by
  filter_upwards [eventually_gt_atTop T.B.cost,eventually_ge_atTop 0] with t hc ht x h
  by_contra! hx
  obtain ⟨y,hy,hyx⟩ := exists_between hx
  obtain ⟨r,hr,hrx⟩ := exists_between hyx
  obtain ⟨W,hw,h₀,hc'⟩ := ((eventually_ge_atTop 1).and ((h r hrx).and
    (T.cap_cash ht hc (sub_pos.mpr hy)))).exists
  obtain ⟨P,hP,hp⟩ := h₀
  obtain ⟨F,hF⟩ := exists_fleet T.showData.all W hw (hP.and hc')
  obtain ⟨X,hX,k⟩ := hp F (fun i => (hF i).1)
  have u := k.trans (Finset.sum_le_sum (fun i _ => (hF i).2 (X i) (hX i)))
  rw [add_sub_cancel, ← Finset.mul_sum, F.width, mul_le_mul_iff_left₀ (one_pos.trans_le hw)] at u
  exact hr.not_ge u

end Trial
end OAI.NumberTheory.ShaFiniteness.Area
