module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsDraft
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.Seam
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Gliding with a common marker

Reduction of neutrality to Float-clearance for individual coins.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Topology

variable {I : Type} {M : Machine I}

/-- Vacancy input for Windlass. -/
def FloatClear (s : Station I) (p : Lamps M) :=
  ∀ (Y : I → Tokens) (g : Coins M Y), Allowed s.U s.K s.F Y →
    Approaches s.U s.F (fun i => (Y i).width) 0 →
    (∀ᶠ i in s.U.f, Mint M i (Y i) (g i)) → Vacant s p g

variable {s : Station I} {p : Lamps M} {a b : Batch M.N}
  {y z : I → Qty} {m : I → Marker} {x : Qty} {c : ℝ}

private def TestBill (s : Station I) (p : Lamps M) (R δ : ℝ) (w : I → Qty)
    (m : I → Marker) (ε : ℝ) (i : I) :=
  ∀ A Y, ∀ v : EntryCoin M i Y,
    TestWord s.F (s.K i) R A (m i) ∧ Margin s.F δ A ∧
    Y ⊆ (s.K i).tokens ∧ Y.Fits s.F ∧ Y.width = w i ∧
    Disjoint A Y ∧ (s.K i).Before Y (m i).word ∧ Mint M i Y v →
      (p i).ν ((p i).eye.map (put M i A Y (A ∪ Y) v)).ker.obj ≤ ε * s.unit m i

private theorem FloatClear.bill (h : FloatClear s p) {w}
    (hw : Approaches s.U s.F w 0) (R) {δ ε} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ i in s.U.f, TestBill s p R δ w m ε i := by
  refine s.U.eventually_forall.mpr fun A => s.U.eventually_forall.mpr fun Y =>
    s.U.eventually_forall.mpr fun v => ?_
  rw [Ultrafilter.eventually_imp]
  intro t
  have u := h Y v
    ⟨t.mono (fun _ q => q.2.2.1), t.mono fun _ q => q.2.2.2.1⟩
    (hw.congr (t.mono fun _ q => q.2.2.2.2.1.symm))
    (t.mono fun _ q => q.2.2.2.2.2.2.2)
    A m R δ hd (t.mono fun _ q => ⟨q.1,q.2.1⟩)
    ⟨t.mono (fun _ q => q.2.2.2.2.2.1), t.mono fun _ q => q.2.2.2.2.2.2.1⟩
  exact (Tendsto.eventually u.1 (ge_mem_nhds he)).mono
    fun i k => (div_le_iff₀ ((s.s i).unit_pos (m i))).mp k

theorem FloatClear.neutral (h : FloatClear s p) (hp : Aboard s p)
    (ha : Moment s a x y m c) (hb : Moment s b x z m c)
    (hx : s.F.White x)
    (gap : Tendsto (fun i => z i - y i) s.U.f (𝓝 0)) (le : ∀ᶠ i in s.U.f, y i ≤ z i)
    {f : Tape M a b} (hf : f.Glides s.U) : f.Neutral s p := by
  have level : Level s p a b := ha.sailed.level hb.sailed hx.nonneg gap hp.toFoundation
  have good := fun i => (hp.full i).toGood
  obtain g|splt := Ultrafilter.eventually_or.mp hf
  swap; · exact level.split good splt
  apply level.neutral good
  left
  obtain ⟨R,t⟩ := ha.sailed.test hx.nonneg
  obtain ⟨δ,hd,d⟩ := has_margin hx
  have hw : Approaches s.U s.F (fun i => z i - y i) 0 :=
    ⟨s.F.supports_zero,(hb.near.current.and ha.near.current).mono fun _ k => k.1.sub k.2,
      le.mono (fun _ => sub_nonneg.mpr),gap⟩
  obtain ⟨bnd,bd⟩ := bounded_above ha.mass
  obtain ⟨C,k⟩ := exists_gt (max bnd 0)
  have kc : 0 < C := lt_of_le_of_lt (le_max_right ..) k
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [g,t,ha.near.le,bd,h.bill (m := m) hw R hd (div_pos he kc),
    ha.deck,hb.deck,hb.allowed.valid,hb.allowed.fits]
    with i gi test ya bdi bill da db valid fits
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Lamp.ν_nonneg ..)]
  refine lt_of_le_of_lt (b := (ε/C) * (weight M a i * s.unit m i)) ?_ ?_
  swap
  · exact (mul_lt_mul_of_pos_left (lt_of_le_of_lt (bdi.trans (le_max_left ..)) k)
      (div_pos he kc)).trans_eq (div_mul_cancel₀ _ kc.ne')
  obtain ⟨A,B,Y,X,α,β,v,mint,u⟩ := gi
  obtain ⟨w⟩ := (hp.full i).runs
  obtain ⟨seam,-⟩ := (u.diagonal.arrow w).ker.incl
  rw [Tape.map, ← Lamp.ν_iso _ seam.iso, weight, ← Equiv.sum_comp α.idx,
    (hp.full i).mix_ν,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← (M.bench i).rank_eq ((M.bench i).F.iso (α.pos j).aux)]
  rw [mul_comm ((M.bench i).rank (X j)) (s.unit m i), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Bench.rank_nonneg ..)
  have cat := deg_cat (u.writes.gain j)
  have wA : (A j).width = y i := by rw [← α.wd]; exact (da.1 _).2.2
  have mA := (da.1 (α.idx j)).2.1
  rw [α.wd] at mA
  have q := (db.1 (β.idx j)).2
  rw [β.wd] at q
  have sub : B j ⊆ b.use i := β.wd j ▸ b.subset_use _ _
  have subY : Y j ⊆ B j := cat.eq ▸ Finset.subset_union_right
  rw [← cat.eq]
  apply bill
  refine ⟨by rw [← α.wd]; exact test _, d _ (ya.trans_eq wA.symm),
    subY.trans (sub.trans valid), fits.mono (subY.trans sub), ?_, cat.disj, ?_, mint _⟩
  · dsimp only
    rw [← q.2, ← wA, ← cat.eq, Tokens.width_union cat.disj, add_sub_cancel_left]
  · refine q.1.before.mono (fun _ l => Finset.mem_sdiff.mpr ⟨subY l,?_⟩) (Finset.Subset.refl _)
    exact fun r => Finset.disjoint_left.mp cat.disj (mA.subset r) l

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
