module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Press
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Impression
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Merge
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Garnish
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Daylight

/-! # Clearing royalties -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
open PIT Supply Wall Cache Emission Peak Rees Teller _root_.CategoryTheory

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {D : Collar h p S}
variable {b : x.Buttons} {n : ℕ → ℕ}
open LongBridge Lane Kiosk

variable {Z : Type}

namespace Die

variable [GeneralizedBooleanAlgebra Z] {t : Trolley h Z}
variable {v : Arena S (x.machine m)}

namespace Press
variable {d : D.Die t} {q : Duo D.left D.right v} {R : ℚ}
variable (k : d.Press q R)
include k

lemma positive : 0 < R :=
  k.window.1.trans_le k.window.2

lemma ready : d.kiosk.Ready q := by
  obtain ⟨_,_,e⟩ := k.roll
  exact e.ready

lemma chartered (good : D.A.Good 1) : d.Chartered := by
  obtain ⟨_,_,e⟩ := k.roll
  exact ⟨_,_,_,e.ready,e.available _ good,k.margin,k.window⟩

lemma covered {j : Peak.Side} {s : Rees.Deck (passive D.left D.right j)}
    (g : s.Good) :
    ∀ a : TripLog d.kiosk D.left D.right d.margin j s,
      Bracket.Open q R (packet a) := by
  obtain ⟨_,_,e⟩ := k.roll
  rw [k.margin]
  exact (e.cover _ k.positive _ _ g).1

theorem paying : d.Paid := by
  obtain ⟨_,_,e⟩ := k.roll
  obtain ⟨_,sb⟩ := e.sibling
  obtain ⟨_,l,c⟩ := e.credit
  refine ⟨k.glass, ?_⟩
  intro s a b x y f g
  rw [k.margin] at x y
  let o := d.kiosk.lot D.left D.right s a b
  have op : Bracket.Open q R o :=
    Facade.eligible ⟨e.ready,sb,c,l⟩ k.positive ⟨s,a,b⟩ x y (.inl f)
  have r : D.left.wharf.st.Fork D.right.wharf.st (m.station U (F ∪ G)) :=
    ⟨⟨k.ready.slots,rfl⟩, rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have sync : r.Sync d.kiosk.left.mark d.kiosk.right.mark (m.mark (F ∪ G)) :=
    r.lane_sync (fun i => (m.roster i).last.lane)
  have mark := sync.marked_pair (wx_marked e.ready s a) (wy_marked e.ready b) ()
  obtain ⟨_,mass⟩ := mark.hasMass
  have wh := op.swarm.white
  rw [k.face] at wh
  exact k.paid o op ((wx_yaw s a).trans f) ((wy_yaw _ b).trans g) ⟨mark,wh,mass⟩

end Press
end Die
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
