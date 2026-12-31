module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Ear

/-!
# Dry cover for detector overlaps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] [Nontrivial R] {Q : Quest t R}
  (a : Tune Q)

open Classical

/-- Expense of meeting a different row at its block. -/
def rain (b : Bool) (v w : Q.Row) (ne : w ≠ v) : a.Hazard where
  A := R ∙ wav (a.row w - a.row v)
  sub := by
    rw [Submodule.span_singleton_le_iff_mem,map_sub]
    exact a.work.sub_mem (a.row_work _) (a.row_work _)
  cost := by
    let x := wav (a.row w - a.row v)
    have n : x ≠ 0 := (map_ne_zero_iff _ wav_injective).mpr (sub_ne_zero.mpr (a.row_inj.ne ne))
    have : Nontrivial (R ∙ x) :=
      ⟨⟨x, Submodule.mem_span_singleton_self _⟩,0,fun e => n (congrArg Subtype.val e)⟩
    exact Q.jump_zero (R ∙ x)
  s := Finset.univ.map ⟨(fun j => (b,w,j)), fun _ _ e => congrArg (·.2.2) e⟩
  many := by simp

lemma rain_mem {p b v w} {ne : w ≠ v} (h : p ∈ (a.rain b v w ne).s) :
    ∃ j, p = (b,w,j) := by
  obtain ⟨_,_,e⟩ := Finset.mem_map.mp h
  exact ⟨_,e.symm⟩

lemma rain_le (b v w) (ne : w ≠ v) :
    a.listen b w (a.own v w) ⊓ a.listen b w (a.rival v w) ≤ (a.rain b v w ne).event.yes := by
  rw [listen_own,listen_rival _ _ _ _ ne,Hazard.le_iff]
  intro p h
  obtain ⟨j,rfl⟩ := a.rain_mem h
  refine (inf_le_inf (knot_le _ j) (knot_le _ j)).trans ?_
  let p := some (b,w,j)
  let A := (a.rain b v w ne).A
  refine a.zoom.monotone fun i => ?_
  have t := (a.sharp i p).sound.overlap (d:=a.e*a.unit i p) (a.row v) (a.row w)
  have u : (a.C i p).hot (a.unit i p) A (6*(a.e*a.unit i p)) ≤
      (a.X p A i).pos.ge (a.heat p (spanLen A-6*a.e) i) :=
    Score.ge_antitone _ (by unfold heat; exact le_of_eq (by ring))
  exact (inf_le_inf inf_le_right inf_le_right).trans (t.trans u)

variable (r : Bool → Q.Row)

def storm (i : {p : Bool × Q.Row // p.2 ≠ r p.1}) :=
  a.rain i.val.1 (r i.val.1) i.val.2 i.property

def cloud := pile fun i => (a.storm r i).event.yes

lemma cloud_flat : a.scene.Horiz (a.cloud r) :=
  Series.horiz_pile fun _ => (a.storm ..).flat.1

lemma cloud_dry {x} (h : a.scene.Horiz x) (le : x ≤ a.floor) :
    Disjoint x (a.cloud r) := by
  refine a.dry h le _ fun i j n => Finset.disjoint_left.mpr fun p u v => ?_
  obtain ⟨_,rfl⟩ := a.rain_mem u
  obtain ⟨_,e⟩ := a.rain_mem v
  exact n (Subtype.ext (congrArg (fun p => (p.1,p.2.1)) e))

lemma overlap (b) :
    a.pos b (r b) ⊓ a.neg b (r b) ≤ a.cloud r := by
  refine (a.strip ..).trans (pile_le.mpr fun w => ?_)
  by_cases e : w = r b
  · rw [e,listen_null,inf_bot_eq]; exact bot_le
  · unfold cloud
    exact (a.rain_le _ _ _ e).trans (le_pile (fun i => (a.storm r i).event.yes) ⟨(b,w),e⟩)

lemma overlap_disj {x} (h : a.scene.Horiz x) (le : x ≤ a.floor) (b v) :
    Disjoint x (a.pos b v ⊓ a.neg b v) :=
  (a.cloud_dry (fun _ => v) h le).mono_right (a.overlap (fun _ => v) b)

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
