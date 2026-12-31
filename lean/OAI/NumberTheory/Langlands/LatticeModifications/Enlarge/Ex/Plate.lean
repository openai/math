module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture.Credential
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-!
# Budget on plate inventory
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex

open PIT Supply Touchdown Filter

variable {I : Type}

private lemma mark {U : UFrame I} {d : Deck U} {x : Roster I} {F}
    (h : x.Decks d F) : Last d (fun i => (x.mark F i).word) := by
  have fee₀ (m : Marker) : fee m.word = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨_,_,rfl⟩ := Marker.mem_word.mp ht
    rfl
  refine ⟨?_,by simpa only [fee₀,zero_div] using (tendsto_const_nhds (x := (0:ℝ)) (f := U.f))⟩
  filter_upwards [h.leading.2,h.growing.eventually (eventually_gt_atTop 0),h.lane] with i a n e
  rw [← e]
  exact (Lane.marker_subset a.has.2 _ _ n).trans (Lane.cell_subset le_rfl (Nat.zero_le _))

private lemma inventory {D ι : Type} [AddCommGroup D]
    {M : Machine I} {B : Playbill M D ι} (setup : B.Setup)
    (x : B.seeds.Obj) (p : B.edict.Packet)
    {d : Deck B.edict.st.U}
    (a : Last d B.stamp.text)
    (b : Last d (B.grove.grain x.1).w)
    (c : Last d p.val.box.use) :
    Last d (B.plate x p.val).box.use := by
  have ok := setup.context x
  have marked := ok.marked.clean
  rw [← B.stamp.use] at a
  rw [← (B.grove.grain x.1).box_use] at b
  have v : Last d (B.context x).sheet.box.use :=
    (a.union b).mono (((ok.stamp.marked (D := D)).clean).use_mul ok.parcel.clean)
  have k : B.edict.loom.OK _ := p.ok
  exact (v.union c).mono (marked.use_mul k.clean)

namespace Fixture

variable {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (e : Fixture K T) {p s d} (h : e.Funds p s d)
include h

theorem stamp_budget : Last d e.bill.stamp.text :=
  mark h.age.decks

theorem plate_budget (k : e.Credential)
    (q : ∀ x, e.q x → Last d x.w)
    (x : e.H.Obj) (y : e.bill.edict.Packet) (l : Last d y.val.box.use) :
    Last d (e.bill.plate (e.paidIncl.obj x) y.val).box.use :=
  inventory k.paidSetup _ y (e.stamp_budget h) (q _ x.1.property) l

end Fixture
end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
