module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Soil
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Transplant
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Width padding in Turnip Greenery

From limiting to current width order by minting a denominator.
The first step directly adapts the `../../Bonus/Port/Settlement` padding lemma.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge

open Supply Aglet Turnip Filter

variable {I : Type} {M : Machine I} {H : Hedge M}

private lemma padding (h : H.Soil) (a b : H.Plot) :
    ∃ z : Aglet I, H.Ready z ∧ z.width = 0 ∧ Free H.st.U b.val.ag z ∧
      ∀ᶠ i in H.st.U.f, z.year i = a.val.year i - a.val.width := by
  obtain ⟨l,L⟩ := h.lane
  have w : Approaches H.st.U H.st.F a.val.year a.val.width := a.property.width
  let y i := a.val.year i - a.val.width
  have fee : Approaches H.st.U H.st.F y 0 :=
    ⟨H.st.F.supports_zero, w.current.mono fun _ t => t.sub w.supports,
      w.le.mono fun _ => sub_nonneg.mpr,
      by simpa using w.tendsto.sub_const a.val.width⟩
  have Wa := L.wallet a.property.usage.valid w
  have Wb := Wallet.const L.growing w.supports
  have wallet : Wallet H.st.U H.st.F l y := by
    refine Wallet.of_tendsto L.growing fee.current ?_ fee.tendsto
    filter_upwards [Wa.grid,Wb.grid] with i u v c
    exact (u c).sub (v c)
  have t := b.property.usage
  obtain ⟨X,u,r⟩ := L.refill h.role t.spare.batchSpare t.valid wallet
  let z : Aglet I := ⟨X,0⟩
  have cost : z.year =ᶠ[H.st.U.f] y := r.mono fun _ e => e.2.2
  exact ⟨z, ⟨u,fee.congr cost.symm⟩, rfl, r.mono (fun _ e => e.1.disjoint), cost⟩

lemma margin {T : Turnip M} {peel} (h : H.Soil) (j : H.Basic)
    (v : T.Strong H H.guard peel) {a b : H.Plot}
    (l : a.val.width ≤ b.val.width) :
    ∃ (c : H.Plot) (d : H.grove.edge b c), T.Sown H d.shoot ∧
      ∀ᶠ i in H.st.U.f, a.val.year i ≤ c.val.year i := by
  obtain ⟨z,u,e,gap,fee⟩ := padding h a b
  let r := b.val.ag
  let A := r.w ⊔ z.w
  have w : H.Using A := Usage.union b.property.usage u.usage
  obtain ⟨X,m,t⟩ := h.patch.trays w H.st.F.supports_zero
  have k : H.guard.Narrower H.guard H.st.U :=
    ⟨.of_forall fun _ _ _ _ _ y => y⟩
  have ok : ∀ᶠ i in H.st.U.f, (M.bench i).S.Bank (H.region i) ∧ H.region i ≤ H.region i :=
    j.bank.mono fun _ p => ⟨p,le_rfl⟩
  obtain ⟨n,f,rx,-,bfr⟩ := t.pick (v.issue k t ok u le_sup_right e)
  obtain ⟨_,f,-⟩ := f rx bfr
  let x := diag (-0) X n
  change H.Before (r.w ⊔ z.w) x at bfr
  have fresh : Free H.st.U r (z+x) := (gap.symm.add bfr.left.free.symm).symm
  refine ⟨⟨_,b.property.plus f.toReady fresh⟩, ⟨_,f.legal rfl fresh⟩, f.sown rfl fresh,?_⟩
  have low : ∀ᶠ i in H.st.U.f, (-0) ≤ x.year i := rx.width.le
  rw [neg_zero] at low
  filter_upwards [fee,fresh,bfr.right.free,b.property.width.le,low] with i eq p q yr lo
  change a.val.year i ≤ (r+(z+x)).year i
  rw [year_add _ p,year_add _ q,eq, ← add_assoc]
  refine le_trans ?_ (le_add_of_nonneg_right lo)
  rw [add_comm, sub_add_eq_add_sub]
  exact le_sub_iff_add_le.mpr (add_le_add_right (l.trans yr) _)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge
