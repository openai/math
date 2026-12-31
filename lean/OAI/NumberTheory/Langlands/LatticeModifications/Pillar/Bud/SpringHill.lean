module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Bud.SpringField
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual.Twists
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Peeling with blocks

For a block, the total step may not be an official step (starts predicate).
We can still combine promotion by composing the individual rewards, using
twined wages.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar
open PIT Filter Supply
open scoped Ac

namespace Bud
open Holders
open scoped Topology

variable {I σ H : Type} [AddCommGroup H] {M : Machine I}
variable {s : Station I} {p : Lamps M} {O : Orchard σ} {q : Annual s p O H}
variable {h : Holders p} {F : O.Fee → h.Panel}
variable {w x y : Qty} {a b c : O.Fee} {t : ℝ}

open Annual Cube
variable {n : ℕ} {Y : Fin n → I → Tokens} {A : I → Tokens} {m : I → Marker}

variable {U : Finset (Fin n)} {j : Fin n}

def packet (Y : Fin n → I → Tokens) (U : Finset (Fin n)) (i) :=
  U.biUnion (fun j => Y j i)

theorem packet_empty : packet Y ∅ = fun _ => ∅ := by funext; simp [packet]

theorem packet_sing : packet Y {j} = Y j := by funext; simp [packet]

theorem packet_sub (i) : packet Y U i ⊆ full Y i := by
  intro b hb
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hb
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩

theorem packet_sub' (i) : Y j i ⊆ full Y i :=
  fun _ hb => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hb⟩

theorem packet_cat (hY : Block s w Y) (hj : j ∉ U) :
    Cat s (packet Y U) (Y j) (packet Y (insert j U)) := by
  filter_upwards [hY.disj] with i hi
  constructor
  · apply Finset.disjoint_left.mpr
    intro b hb
    obtain ⟨k,hk,h⟩ := Finset.mem_biUnion.mp hb
    exact Finset.disjoint_left.mp (hi (ne_of_mem_of_not_mem hk hj)) h
  · rw [Finset.union_comm]; simp [packet]

def lift (A : I → Tokens) (Y : Fin n → I → Tokens) (U : Finset (Fin n)) (i) :=
  A i ∪ packet Y U i

theorem lift_empty : lift A Y ∅ = A := by funext; simp [lift,packet_empty]

theorem lift_insert :
    lift A Y (insert j U) = fun i => lift A Y U i ∪ Y j i := by
  funext
  rw [lift, lift, Finset.union_assoc, Finset.union_comm (packet ..)]; simp [packet]

theorem lift_fit (f : Fits s A m (full Y)) (hY : Block s w Y) (hj : j ∉ U) :
    Fits s (lift A Y U) m (Y j) where
  disj := by
    filter_upwards [f.disj,packet_cat hY hj] with i hi g
    exact Finset.disjoint_union_left.mpr ⟨hi.mono_right (packet_sub' i),g.disj⟩
  before := f.before.mono fun i hi => hi.mono (packet_sub' i) (by rfl)

theorem lift_later (f : Fits s A m (full Y)) (hY : Block s w Y) (hj : j ∉ U) :
    Later s (lift A Y U) (Y j) (lift A Y (insert j U)) m :=
  ⟨lift_fit f hY hj,.of_forall (congrFun lift_insert)⟩

theorem chunk_width (hw : s.F.White w) (hY : Block s w Y) :
    HasWidth s.U s.F (Y j) w :=
  (Approaches.const hw.supports).congr ((hY.steps j).width.mono fun _ h => h.symm)

namespace Sun
variable (u : Sun q h F)
include u

theorem climbs (f : Fits s A m (full Y)) (hY : Block s w Y)
    (hw : s.F.White w) (z : q.Post 0 A m) :
    q.Post 0 (lift A Y U) m ∧
      q.z 0 (lift A Y U) = q.z 0 A + U.card • q.ink w := by
  induction U using Finset.induction_on with
  | empty => simp [lift_empty,z]
  | @insert j U hj ih =>
    constructor
    · rw [lift_insert]
      exact u.step hw (hY.steps j) _ _ ih.1 (lift_fit f hY hj)
    obtain ⟨_,o⟩ := ih.1.mark
    have e : q.z (0+0) (lift A Y (insert j U)) = q.z 0 (lift A Y U) + q.ink w :=
      (lift_later f hY hj).cat.z_add o.width (chunk_width hw hY)
    rw [add_zero] at e
    rw [e,ih.2,Finset.card_insert_of_notMem hj,succ_nsmul,add_assoc]

theorem earns (hw : s.F.White w) (hY : Block s w Y) (ne : U.Nonempty) :
    HasWidth s.U s.F (packet Y U) (U.card • w) ∧
    ∃ x : Button M (packet Y U), q.Runs True 0 0 U.card x := by
  induction U using Finset.induction_on with
  | empty => simp at ne
  | @insert j U hj ih =>
    obtain ⟨y,a⟩ := u.promotes _ hw _ (hY.steps j) _ (u.warm.whole.extensive _ hw)
    have ey : q.Runs True 0 0 1 y :=
      a.earns.runs u.ready.sound (fun _ => a.detects)
    rcases Finset.eq_empty_or_nonempty U with rfl|nn
    · rw [show insert j (∅ : Finset _) = {j} by simp,packet_sing,Finset.card_singleton,one_smul]
      exact ⟨chunk_width hw hY,y,ey⟩
    obtain ⟨wy,x,hx⟩ := ih nn
    have c := packet_cat hY hj
    have wz := c.add wy (chunk_width hw hY)
    rw [← succ_nsmul] at wz
    let z : Button M (packet Y (insert j U)) :=
      fun i => Spigot.twine ((M.book i).mul ..) (x i) (y i)
    rw [Finset.card_insert_of_notMem hj]
    exact ⟨wz,z,hx.join u.ready u.mild.lax hw.nonneg nn.card_pos one_pos ey c
      (.of_forall fun _ => rfl) wy wz⟩

theorem full_raise (hw : s.F.White w) (hY : Block s w Y) (hn : 0 < n)
    (ha : O.Valid a) (hb : O.Valid b) :
    h.RaisesOne s x y (F a) (F b) (F a) (F b) (full Y) := by
  have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩, Finset.mem_univ _⟩
  obtain ⟨_,t,l⟩ := u.earns hw hY ne
  have r := l.submit (by intro v hv _ _ _; simpa)
  simp only [smul_zero] at r
  have k := u.raises (x := x) (y := y) (Y := full Y)
    (fun _ _ z f => (u.climbs (U := .univ) f hY hw z).1)
    r.1 (r.2 trivial) .zero ha hb
  simpa only [add_zero] using k

end Sun

def crest (n : ℕ) : Vtx n := fun _ => true

def faceSet (v : Vtx n) := Finset.univ.filter fun j => v j = true

def peakWord (A : I → Tokens) (Y : Fin n → I → Tokens) (v : Vtx n) :=
  lift A Y (faceSet v)

@[simp] theorem mem_faceSet {v : Vtx n} : j ∈ faceSet v ↔ v j = true := by simp [faceSet]

theorem crest_set : faceSet (crest n) = Finset.univ := by ext; simp [crest]

theorem crest_level : level (crest n) = n := by simp [crest,level]

theorem crest_word : peakWord A Y (crest n) = fun i => A i ∪ full Y i := by
  rw [peakWord, crest_set]
  rfl

theorem crest_src {v} (d : Step v (crest n) j) :
    peakWord A Y v = fun i => A i ∪ partialAt Y j i := by
  have e : faceSet v = Finset.univ.erase j := by
    ext k
    by_cases h : k = j
    · simp [h,d.src]
    · simp [h,d.same k h,crest]
  rw [peakWord,e]
  rfl

theorem face_card (v : Vtx n) : (faceSet v).card = level v := by
  rw [level,← Finset.sum_filter]
  simp [faceSet]

theorem Sun.peaks (u : Sun q h F) (f : Fits s A m (full Y)) (hY : Block s w Y)
    (hw : s.F.White w) (z : q.Post 0 A m) (v) :
    q.Post 0 (peakWord A Y v) m ∧
      q.z 0 (peakWord A Y v) = q.z 0 A + level v • q.ink w := by
  rw [← face_card]; exact u.climbs f hY hw z

theorem peak_later (f : Fits s A m (full Y)) (hY : Block s w Y) {v t} (d : Step v t j) :
    Later s (peakWord A Y v) (Y j) (peakWord A Y t) m := by
  have e : faceSet t = insert j (faceSet v) := by
    ext k
    by_cases h : k = j
    · simp [h,d.tgt]
    · simp [h,d.same k h]
  rw [peakWord,peakWord,e]
  exact lift_later f hY (by simp [d.src])

end Bud
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
