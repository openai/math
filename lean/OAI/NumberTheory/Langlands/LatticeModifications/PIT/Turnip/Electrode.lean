module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Volts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bidder
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SowAsh
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard

/-! # Bare turnip -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Turnip
open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}
  {p : Lamps M} {H : Hedge M}

private theorem harvest
    (found : Foundation H.st p) (fl : unitFloor H.st p)
    (bank : BankZone H.st.U H.region) (all : H.guard = Guard.any M)
    {q : Petition M} (h : (volts p H.st).Asks H False q)
    {x : Aglet I} {m} (t : Trial H q x m) :
    ∃ v : Coins M (q.Y x), Patient H.st p m v ∧ Leaf (electrical p) H.guard H q x v := by
  have coh : H.Coherent := by
    unfold Hedge.Coherent
    rw [all]
    exact .of_forall fun _ => Guard.coherent_any
  have good i := (found.furnished i).toGood
  have sm := t.small_drive h (fun _ _ n => n.green) found.toAdjusted good
  obtain ⟨_,r,k⟩ := eventually_iff_exists_mem.mp (bank.and (t.backs h coh))
  have bid i (a : _) := bid_lead (found.furnished i) (k i a).1
    (k i a).2.1 (k i a).2.2
  have : ∀ i, Nonempty (TokenBid (M.V i (q.Y x i))) :=
    fun i => ⟨⟨⟨tUnit _,0⟩,0⟩⟩
  choose! w y pay loss support eq using bid
  have ae := eventually_mem_set.mpr r
  refine ⟨fun i => (w i).coin, patient_of_trim fl good (fun i => (w i).trim)
    (ae.mono fun i a => (pay i a).2.1) ?_, y, ?_⟩
  · apply sm.less_const 1
    filter_upwards [ae] with i a
    rw [mul_one]
    exact ((w i).coker_top (good i)).le.trans (loss i a)
  · rw [all]
    filter_upwards [ae] with i a
    refine ⟨fun _ => trivial,trivial,(pay i a).2.2.2,support i a,?_⟩
    unfold electrical Petition.change
    rw [(p i).eye.map_sub,eq i a,sub_self]

/-- Bare solver turnip. -/
theorem volts_strong
    (found : Foundation H.st p) (fl : unitFloor H.st p)
    (bank : BankZone H.st.U H.region) (all : H.guard = Guard.any M) :
    (volts p H.st).Strong H H.guard False := by
  obtain ⟨l,L,_⟩ := found.stock.has_opening
  have : H.st.U.CI := ⟨_,L⟩
  refine ⟨fun h => cash_same h,fun h x => cash_repot h x (Aglet.Free.zero ..),?_,?_⟩
  · intro Y m r _ b
    refine ⟨_,L,?_⟩
    intro k _ _ x ready
    obtain ⟨_,s,b⟩ := eventually_iff_exists_mem.mp b
    choose! g a z using fun i h => mint_bank (found.furnished i).supply (b i h).1 (x.w i)
    have ae := eventually_mem_set.mpr s
    refine ⟨g,(found.calm.mint ready.usage.toAllowed ready.width (ae.mono a)).vacant,?_,ae.mono z⟩
    rw [all]
    exact .of_forall fun _ _ => trivial
  · intro q h X m t lim
    choose v patient leaf using fun n => harvest found fl bank all h (t n)
    obtain ⟨pk,lim⟩ := h.pinkish t lim
    apply paid_leaf (green := Vacant H.st p) leaf
    have ps := pool_shrinking (.of_forall fun n =>
      ⟨(pk n).streak found.toAdjusted,(pk n).width.tendsto⟩) lim
    exact (found.calm.patient ps (.of_forall patient)).vacant

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Turnip
