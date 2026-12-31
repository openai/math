module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.Graft.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer

/-!
# Splitting stations

`X.Fork Y Z` expresses face and parameter compatibility. For
`h : X.Fork Y Z`, `h.Sync mx my m` expresses marker compatibility
(the markers are for their faces and their words fit together),
without any validity, gate, or finality assumptions.

Examples: splitting a joint marker, or using lane-last on all three
faces. With this sync, gate conditions are interchangeable.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT.Station
open Supply
variable {I : Type}

structure Fork (X Y Z : Station I) : Prop where
  graft : X.F.Graft Y.F Z.F
  U : X.U = Z.U
  K : X.K = Z.K
  scale : X.s = Z.s
  batch : X.batch = Z.batch
  U' : Y.U = Z.U
  K' : Y.K = Z.K
  scale' : Y.s = Z.s
  batch' : Y.batch = Z.batch

namespace Fork
variable {X Y Z : Station I} (h : X.Fork Y Z)

structure Sync (_ : X.Fork Y Z) (mx my m : I → Marker) : Prop where
  left : ∀ᶠ i in Z.U.f, (mx i).For X.F
  right : ∀ᶠ i in Z.U.f, (my i).For Y.F
  joint : ∀ᶠ i in Z.U.f, (m i).For Z.F
  word : ∀ᶠ i in Z.U.f, (mx i).word ∪ (my i).word = (m i).word

include h

lemma symm : Y.Fork X Z :=
  ⟨h.graft.symm, h.U', h.K', h.scale', h.batch', h.U, h.K, h.scale, h.batch⟩

lemma lift {p : I → Prop} (hp : ∀ᶠ i in X.U.f, p i) : ∀ᶠ i in Z.U.f, p i := h.U ▸ hp
lemma lower {p : I → Prop} (hp : ∀ᶠ i in Z.U.f, p i) : ∀ᶠ i in X.U.f, p i := h.U ▸ hp

variable {A B : I → Tokens} {roles : Roles I}

lemma allowed (a : Allowed X.U X.K X.F A) : Allowed Z.U Z.K Z.F A := by
  rw [← h.U, ← h.K]
  exact a.enlarge (.of_forall fun _ => le_rfl) h.graft.sub

lemma apart (a : Allowed X.U X.K X.F A) (b : Allowed Y.U Y.K Y.F B) :
    ∀ᶠ i in Z.U.f, Disjoint (A i) (B i) := by
  filter_upwards [h.lift a.fits, h.symm.lift b.fits] with i using h.graft.apart

lemma usage (a : Usage X.U X.K X.F roles A) : Usage Z.U Z.K Z.F roles A := by
  rw [← h.U, ← h.K]
  exact a.enlarge (.of_forall fun _ => le_rfl) h.graft.sub (.of_forall fun _ => subset_rfl)

lemma approaches {y x} (a : Approaches X.U X.F y x) : Approaches Z.U Z.F y x := by
  rw [← h.U]
  exact a.enlarge h.graft.sub

lemma cut_usage (a : Usage Z.U Z.K Z.F roles A) :
    Usage X.U X.K X.F roles (fun i => (A i).onSlots X.F.slots) := by
  rw [h.U, h.K]
  have a' := a.mono (B := fun i => (A i).onSlots X.F.slots)
     (.of_forall fun _ => Finset.filter_subset ..)
  exact ⟨⟨a'.valid, a.fits.mono fun _ => h.graft.fit⟩, a'.regular, a'.roles, a'.spare⟩

lemma cut_sync {m} (hm : ∀ᶠ i in Z.U.f, Marker.For (m i) Z.F) :
   h.Sync (fun i => (m i).onSlots X.F.slots) (fun i => (m i).onSlots Y.F.slots) m :=
  ⟨hm.mono fun _ => h.graft.cut_for, hm.mono fun _ => h.graft.symm.cut_for, hm,
    hm.mono fun _ => h.graft.word_cut⟩

lemma lane_sync (l : I → Lane) :
   h.Sync (fun i => (l i).last X.F) (fun i => (l i).last Y.F) (fun i => (l i).last Z.F) :=
  ⟨.of_forall fun _ => Lane.marker_for .., .of_forall fun _ => Lane.marker_for ..,
    .of_forall fun _ => Lane.marker_for .., .of_forall fun _ => h.graft.lane_word _⟩

namespace Sync
variable {h} {mx my m : I → Marker} (s : h.Sync mx my m)
include s

lemma symm : h.symm.Sync my mx m :=
  ⟨s.right, s.left, s.joint, s.word.mono fun _ => (Finset.union_comm _ _).trans⟩

lemma sub : ∀ᶠ i in Z.U.f, (mx i).word ⊆ (m i).word :=
  s.word.mono fun _ e => e ▸ Finset.subset_union_left

lemma addr : ∀ᶠ i in Z.U.f, X.F.Nonempty → (mx i).addr = (m i).addr := by
  filter_upwards [s.left, s.sub] with i a b ne
  obtain ⟨t, ht⟩ := a.nonempty ne
  exact (Marker.addr_of_mem ht).symm.trans (Marker.addr_of_mem (b ht))

lemma gate_left (g : ∀ᶠ i in Z.U.f, Z.Gate (m i)) : ∀ᶠ i in X.U.f, X.Gate (mx i) := by
  apply h.lower
  filter_upwards [s.addr, g] with i a b ne
  rw [a ne, h.batch]
  exact b (ne.mono h.graft.sub)

lemma gate (gx : ∀ᶠ i in X.U.f, X.Gate (mx i)) (gy : ∀ᶠ i in Y.U.f, Y.Gate (my i)) :
     ∀ᶠ i in Z.U.f, Z.Gate (m i) := by
  filter_upwards [s.addr, s.symm.addr, h.lift gx, h.symm.lift gy] with i ax ay bx by' ne
  rw [← h.graft.union, Finset.union_nonempty] at ne
  rcases ne with e | e
  · rw [← ax e, ← h.batch]
    exact bx e
  · rw [← ay e, ← h.batch']
    exact by' e

lemma unit : ∀ᶠ i in Z.U.f, (Z.s i).unit (m i) = (X.s i).unit (mx i) * (Y.s i).unit (my i) := by
  filter_upwards [s.left, s.right, s.word] with i a b e
  unfold Scale.unit
  rw [← e, h.scale, h.scale', Finset.prod_union (h.graft.apart a.2.2 b.2.2)]

lemma final_left (p : FinalMarker Z.U Z.K Z.F m) : FinalMarker X.U X.K X.F mx := by
  rw [h.U, h.K]
  refine ⟨?_, p.roleSpare.mono s.sub, fun A a v => ?_⟩
  · filter_upwards [s.left, p.valid, s.sub] with i a v e using ⟨a, e.trans v.2⟩
  · filter_upwards [p.later A a v, s.sub] with i g e using g.mono (Finset.Subset.refl _) e

lemma finalMarker (px : FinalMarker X.U X.K X.F mx) (py : FinalMarker Y.U Y.K Y.F my) :
   FinalMarker Z.U Z.K Z.F m := by
  rw [h.U, h.K] at px
  rw [h.U', h.K'] at py
  refine ⟨?_, (px.roleSpare.union py.roleSpare).mono (s.word.mono fun _ e => by simp [e]),
    fun A a v => ?_⟩
  · filter_upwards [s.word, s.joint, px.valid, py.valid] with i e g a b
    exact ⟨g, e ▸ Finset.union_subset a.2 b.2⟩
  · filter_upwards [s.word, px.later A a v, py.later A a v] with i e a b
    exact e ▸ a.union_right b

end Sync
end Fork
end PIT.Station

end OAI.NumberTheory.Langlands.LatticeModifications
