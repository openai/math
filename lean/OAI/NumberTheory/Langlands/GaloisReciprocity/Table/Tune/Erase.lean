module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Grade

/-!
# Erase assigned notes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] {Q : Quest t R}
  (a : Tune Q)

/-- Main-row bed with reserve fee. -/
def bed (v) := knot (fun p : a.Main => a.note (some p) v) ⊓ a.fee none

def floor := pile a.bed

lemma part_bed (v) : a.part v ≤ a.bed v :=
  le_inf (le_knot.mpr fun _ => a.part_note v _) ((a.part_note v _).trans (a.note_fee ..))

lemma V_floor : a.V ≤ a.floor := by
  have e : a.see a.totalPass = pile a.part := a.zoom.see_join _
  exact (a.totalV.trans_eq e).trans (pile_mono a.part_bed)

lemma bed_note (v p) : a.bed v ≤ a.note (some p) v :=
  inf_le_left.trans (knot_le _ p)

lemma bed_guard (v) : a.bed v ≤ a.guard := by
  refine le_inf (le_knot.mpr fun p => ?_)
    (le_knot.mpr fun p => (a.bed_note v p).trans (a.note_peg ..))
  cases p with
  | none => exact inf_le_right
  | some p => exact (a.bed_note v p).trans (a.note_fee ..)

lemma floor_guard : a.floor ≤ a.guard := pile_le.mpr a.bed_guard

open Classical

def assigned (d : Finset a.Main) (h : Bool) (j : Q.Row ↪ a.Main) (v : Q.Row) :=
  if j v ∈ d then a.clean (j v) h else a.noisy (j v) h v

variable (d : Finset a.Main) (h : Bool) (j : Q.Row ↪ a.Main)

lemma assigned_solo (v) :
    ∃ P z, a.assigned d h j v = a.ask P z ∧ a.Solo (some (j v)) P := by
  unfold assigned
  split <;> exact ⟨_,_,rfl,a.soloD _ _ _⟩

lemma assigned_net : Event.Net (a.assigned d h j) := by
  refine Event.Net.of_pair fun u v ne => ?_
  obtain ⟨_,_,e,h1⟩ := a.assigned_solo d h j u
  obtain ⟨_,_,f,h2⟩ := a.assigned_solo d h j v
  rw [e,f]
  exact h1.comm h2 (fun t => ne (j.injective (Option.some.inj t)))

def call := pile (fun v => (a.assigned d h j v).yes)

lemma call_start : a.floor ≤ a.call ∅ h j := by
  refine pile_mono fun v => ?_
  rw [assigned,ite_eq_right (Finset.notMem_empty _)]
  exact (a.bed_note ..).trans (a.noisy_ge ..)

lemma call_wipe {p} (hp : p ∉ d) {x} (le : x ≤ a.call d h j) (s) :
    a.wipe p s x ≤ a.call (insert p d) h j := by
  have same v (ne : j v ≠ p) : a.assigned d h j v = a.assigned (insert p d) h j v := by
    simp only [assigned,Finset.mem_insert, ne,false_or]
  have away v (ne : j v ≠ p) :
      (a.assigned d h j v).Splits (a.high p s).yes ∧
      (a.lowGrade p s).Splits (a.assigned d h j v).yes := by
    obtain ⟨_,_,e,t⟩ := a.assigned_solo d h j v
    have n : some (j v) ≠ some p := fun e => ne (Option.some.inj e)
    rw [e]
    exact ⟨(t.comm (a.soloX _ _) n).1, ((a.soloX _ _).neg.comm t n.symm).1⟩
  by_cases m : ∃ v, j v = p
  · obtain ⟨u,rfl⟩ := m
    refine (a.assigned_net d h j).update (i:=u) (fun v n => same v (j.injective.ne n)) ?_
      (fun v n => (away v (j.injective.ne n)).1) (fun v n => (away v (j.injective.ne n)).2) le
    rw [assigned,ite_eq_right hp,assigned,ite_eq_left (Finset.mem_insert_self ..)]
    exact a.grade ..
  · push Not at m
    unfold call
    rw [← funext (fun v => same v (m v))]
    exact ((a.lowGrade p s).proj_mono (inf_le_left.trans le)).trans
      (Event.splits_pile fun v => (away v (m v)).2).proj_le

/-- Paid and dense after erasure. -/
structure Clear (x : a.scene.F) : Prop where
  flat : a.scene.Horiz x
  kept : x ≤ a.guard
  dense (h : Bool) (j : Q.Row ↪ a.Main) : x ≤ pile (fun v => (a.clean (j v) h).yes)

lemma Clear.proj {a : Tune Q} {x} (g : a.Clear x) {e} (f : a.scene.Flat e)
    (k : e.Splits a.guard) (s : ∀ p h, e.Splits (a.clean p h).yes) :
    a.Clear (e.proj x) where
  flat := f.proj g.flat
  kept := (e.proj_mono g.kept).trans k.proj_le
  dense h j := (e.proj_mono (g.dense h j)).trans (Event.splits_pile fun _ => s _ _).proj_le

/-- Erase all leaves while staying in a cap. -/
lemma erase {x w} (f : a.scene.Horiz x) (le : x ≤ a.floor) (cap : x ≤ w)
    (ne : x ≠ ⊥) (k : ∀ p s, (a.lowGrade p s).Splits w) :
    ∃ y, a.Clear y ∧ y ≤ w ∧ y ≠ ⊥ := by
  have run (d : Finset a.Main) : ∃ y, a.scene.Horiz y ∧ y ≤ a.guard ∧ y ≤ w ∧ y ≠ ⊥ ∧
      ∀ h j, y ≤ a.call d h j := by
    induction d using Finset.induction_on with
    | empty =>
      exact ⟨_,f,le.trans a.floor_guard,cap,ne,fun _ _ => le.trans (a.call_start ..)⟩
    | @insert p d m ih =>
      obtain ⟨y,g,r,t,n,c⟩ := ih
      obtain ⟨s,safe⟩ := a.wipe_alive p n
      exact ⟨_,a.wipe_flat p s g,
        ((a.lowGrade p s).proj_mono (inf_le_left.trans r)).trans (a.low_guard ..).proj_le,
        ((a.lowGrade p s).proj_mono (inf_le_left.trans t)).trans (k p s).proj_le, safe,
        fun h j => a.call_wipe d h j m (c h j) s⟩
  let := Fintype.ofFinite a.Main
  obtain ⟨y,g,r,t,n,c⟩ := run Finset.univ
  refine ⟨_,⟨g,r, fun h j => ?_⟩,t,n⟩
  simpa only [call,assigned, Finset.mem_univ, ite_true] using c h j

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
