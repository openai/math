module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Poster.Lobby
import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Reel
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Vestiaire

Disjointness between X notice locker and flare packing; locking
every (even outer-dependent) term of the annual packet. The text
on the alternate peak layout "playbill" is the literal union of
the text on the notice and the flare packing.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

namespace Ticket

variable (t : Ticket o)

abbrev beacon := extraText w t.pref

lemma apart_marks :
    ∀ᶠ i in v.wheel.U.f,
      Disjoint (t.pref i) (w.left.text i) ∧ Disjoint (t.pref i) (w.right.text i) := by
  have h := (o.sibling.final.2 _ t.usage.toAllowed t.usage.spare).disjoint
  unfold Stamp.text
  simp only [o.clear.left,o.clear.right]
  filter_upwards [h] with _ h
  constructor <;> apply h.mono_right <;> unfold Slots.markers <;>
    rw [Marker.word_onSlots] <;> exact Slots.subset ..

lemma satellite_use (o : Opera x y v U w) :
    Usage v.wheel.U y.wharf.st.K y.F
      (fun i => (v.wharf.roles i)ᶜ) w.satellite.w := by
  have h := o.ready.satellite.usage
  rw [Grain.sheet,Grain.box,Batch.use_word] at h
  rw [o.right.uf]
  exact h

lemma beacon_grade :
    ∀ᶠ i in v.wheel.U.f, deg (t.beacon i) = t.syllables i := by
  have sat := satellite_use o
  have h := roles_apart sat t.usage
    (Eventually.of_forall fun _ => Set.disjoint_left.mpr fun _ a b => a b.1)
  rw [o.right.uf] at sat
  have e := (o.ready.right.2 _ sat.toAllowed sat.spare).disjoint
  rw [← o.right.uf] at e
  filter_upwards [t.apart_marks,h,e] with i m g k
  rw [beacon,extraText,deg_union, deg_union k.symm]
  · rfl
  · exact Finset.disjoint_union_left.mpr ⟨m.2.symm,g⟩

variable (p : Poster x w)

lemma avoid :
    ∀ᶠ i in x.wharf.st.U.f, Disjoint (w.left.text i ∪ p.boxOffice i) (t.beacon i) := by
  have xl := (o.ready.left.1.allowed.union (p.reserve o).toAllowed).fits
  have r := o.ready.right.1.allowed.fits
  have s := (satellite_use o).fits
  have q := (p.kernel o).usage
  rw [← o.left.uf] at xl q ⊢
  rw [← o.right.uf] at r
  have h := roles_apart q t.usage
    (o.ready.seed_role.mono fun _ g => g.mono_right fun _ a => a.1)
  filter_upwards [xl,r,s,h,t.apart_marks,t.safe p.q] with i a b c d e f
  exact Finset.disjoint_union_right.mpr ⟨apart o.ready.slots a (b.union c),
    Finset.disjoint_union_left.mpr
      ⟨e.1.symm,Finset.disjoint_union_left.mpr ⟨d,f.symm⟩⟩⟩

abbrev written (i : I) (j : (p.notice.box i).idx) :=
  word ((p.notice.box i).term j)

/-- Lock the notice term, including an outer-dependent choice. -/
lemma lock (A : v.turret.Year I → Tokens)
    (h : ∀ᶠ i in v.st.U.f, ∃ j, A i = written p i.2 j) :
    Locked x.wharf.st w.left.mark p.width t.beacon A := by
  have k := p.unary o
  refine ⟨p.boxOffice,_,p.reserve o, (t.avoid p).mono
    (fun _ d => d.mono_left Finset.subset_union_right), k.approaches, ?_⟩
  have l := (v.turret.snd _).eventually
    ((k.term.and (p.contains o)).and k.badge)
  rw [← o.left.uf] at l ⊢
  filter_upwards [h,l] with i h e
  obtain ⟨j,h⟩ := h
  rw [h]
  exact ⟨(e.2.1 j).subset,
    (p.notice.box.subset_use _ _).trans e.1.2, (e.1.1 j).2⟩

structure Split (i : I) (j : (p.notice.box i).idx) : Prop where
  disjoint : Disjoint (written p i j) (t.beacon i)
  left : deg (written p i j) = ((p.notice.box i).term j).g
  right : deg (t.beacon i) = t.syllables i

lemma split :
    ∀ᶠ i in v.wheel.U.f, ∀ j, Split t p i j := by
  have h := (t.avoid p).and ((p.contains o).and (p.unary o).term)
  rw [← o.left.uf] at h
  filter_upwards [h,t.beacon_grade] with i h e j
  exact ⟨h.1.mono_left ((p.notice.box.subset_use _ _).trans h.2.1), (h.2.2 j).1, e⟩

lemma Split.read {t : Ticket o} {p : Poster x w} {i : v.turret.Year I} {j}
    (d : Split t p i.2 j) :
    word (((t.playbill p).box i).term (j, ())) = written p i.2 j ∪ t.beacon i.2 :=
  word_of (by rw [deg_union d.disjoint,d.left,d.right]; rfl)

end Ticket

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
