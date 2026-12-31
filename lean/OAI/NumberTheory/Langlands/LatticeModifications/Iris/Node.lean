module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Call
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks

/-! # Activating eligibility from a call -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open PIT Supply Filter
open scoped Topology

variable {I : Type} {s : Station I} {S T : Finset ℕ}
variable {A B : I → Tokens} {m : I → Marker} {x y : Qty}

/-! ## Stamp a payload -/

lemma Payload.node (h : Payload s x A)
    (v : ∀ᶠ i in s.U.f, (m i).For s.F ∧ (m i).word ⊆ (s.K i).tokens)
    (g : ∀ᶠ i in s.U.f, s.Gate (m i))
    (w : RoleSpare s.U (fun i => (m i).word))
    (b : ∀ᶠ i in s.U.f, (s.K i).Before (A i) (m i).word) :
    Node s x (mark m A) m where
  white := h.white
  approaches := h.approaches.congr <| b.mono fun i hi => by
    simp [mark, Tokens.width_union hi.disjoint.symm, Marker.width]
  allowed := Allowed.union
    ⟨v.mono fun _ e => e.2, v.mono fun _ e => e.1.2.2⟩ h.usage.toAllowed
  marked := (b.and v).mono fun _ e => ⟨(Kit.marked_word _ _).union e.1, e.2.1⟩
  gate := g
  spare := Buffered.union w h.usage.spare.roleSpare

lemma Payload.node_final (h : Payload s x A) (j : Final s m) : Node s x (mark m A) m :=
  h.node j.valid j.gate j.roleSpare (j.later _ h.usage.spare h.usage.valid)

lemma Early.usage (j : Early s m) :
    Usage s.U s.K s.F (fun _ => Set.univ) (fun i => (m i).word) where
  valid := j.valid.mono fun _ e => e.2
  fits := j.valid.mono fun _ e => e.1.2.2
  regular := j.valid.mono fun _ e => e.1.regular
  roles := .of_forall fun _ _ _ => trivial
  spare := j.spare

lemma Payload.node_early (h : Payload s x A) (j : Early s m)
    (b : ∀ᶠ i in s.U.f, (s.K i).Before (A i) (m i).word) :
    Node s x (mark m A) m :=
  h.node j.valid j.gate j.spare.roleSpare b

lemma Payload.mark_early (h : Payload s x A) (j : Early s m)
    (b : ∀ᶠ i in s.U.f, (s.K i).Before (A i) (m i).word) :
    Payload s x (mark m A) where
  white := h.white
  usage := j.usage.union h.usage
  approaches := (h.node_early j b).approaches

lemma Node.to_mark (h : Node s x A m)
    (pad : 0 ≤ s.pad) (trim : ∀ C, RoleSpare s.U C → s.trim C) : Mark s x A m where
  white := h.white
  width := {
    supports := h.approaches.supports
    current := h.approaches.current
    le := h.approaches.le
    upper := fun c e he => by
      have : x c < x c + s.pad + e := lt_of_le_of_lt
        (le_add_of_nonneg_right pad) (lt_add_of_pos_right _ he)
      exact (tendsto_pi_nhds.mp h.approaches.tendsto c).eventually
        (ge_mem_nhds this)
  }
  allowed := h.allowed
  marked := h.marked.mono fun _ e => ⟨e.1, e.2.1⟩
  gate := h.gate
  trim := trim _ h.spare

/-! ## Project markers -/

lemma marker_subset (n : Marker) (S) : (n.onSlots S).word ⊆ n.word := by
  rw [Marker.word_onSlots]
  exact Slots.subset ..

private lemma marker_project {F : Face} {n : Marker} (p : n.For F) (S) :
    (n.onSlots S).For (F.onSlots S) := by
  refine ⟨?_, p.2.1, ?_⟩
  · rw [Face.slots_onSlots, ←p.1]; rfl
  · rw [Marker.word_onSlots]; exact Slots.fits p.2.2 S

lemma Final.onSlots (j : Final s m) (S) : Final (s.onSlots S) (Slots.markers m S) where
  valid := j.valid.mono fun _ e => ⟨marker_project e.1 _, (marker_subset ..).trans e.2⟩
  gate := j.gate.mono fun _ e n => e (n.mono (Face.onSlots_subset ..))
  roleSpare := Buffered.mono j.roleSpare (.of_forall fun _ => marker_subset ..)
  later D spare valid := (j.later D spare valid).mono fun _ e =>
    e.mono le_rfl (marker_subset ..)

lemma Early.onSlots (j : Early s m) (S) : Early (s.onSlots S) (Slots.markers m S) where
  valid := j.valid.mono fun _ e => ⟨marker_project e.1 _, (marker_subset ..).trans e.2⟩
  gate := j.gate.mono fun _ e n => e (n.mono (Face.onSlots_subset ..))
  spare := j.spare.mono (.of_forall fun _ => marker_subset ..)

/-! ## Adjoin an increment -/

lemma Node.adjoin (h : Node s x A m) (p : Payload s y B)
    (d : ∀ᶠ i in s.U.f, Disjoint (A i) (B i))
    (b : ∀ᶠ i in s.U.f, (s.K i).Before (B i) (m i).word) :
    Node s (x+y) (fun i => A i ∪ B i) m where
  white := {
    supports := h.white.supports.add p.white.supports
    nonneg := add_nonneg h.white.nonneg p.white.nonneg
    positive := by
      intro r hr
      obtain ⟨k, hk⟩ := h.white.positive r hr
      exact ⟨k, add_pos_of_pos_of_nonneg hk (p.white.nonneg _)⟩
  }
  approaches := h.approaches.union p.approaches d
  allowed := h.allowed.union p.usage.toAllowed
  marked := (h.marked.and b).mono fun _ e => ⟨e.1.1.union e.2, e.1.2⟩
  gate := h.gate
  spare := Buffered.union h.spare p.usage.spare.roleSpare

/-! ## Join marked words -/

lemma slots_disjoint {F : Face} {a b : Tokens}
    (h : a.Fits (F.onSlots S)) (g : b.Fits (F.onSlots T))
    (w : Disjoint S T) :
    Disjoint a b := by
  refine Finset.disjoint_left.mpr fun t ta tb => ?_
  have := h.1 _ ta
  have o := g.1 _ tb
  rw [Face.slots_onSlots] at this o
  exact Finset.disjoint_left.mp w (Finset.mem_inter.mp this).2 (Finset.mem_inter.mp o).2

lemma Node.disjoint {n : I → Marker}
    (h : Node (s.onSlots S) x A m) (g : Node (s.onSlots T) y B n) (w : Disjoint S T) :
    ∀ᶠ i in s.U.f, Disjoint (A i) (B i) :=
  (h.allowed.fits.and g.allowed.fits).mono fun _ e => slots_disjoint e.1 e.2 w

private lemma slots_fast {K : Kit} {F : Face} {n : Marker} {a : Tokens}
    (p : n.For F) (h : K.Marked a (n.onSlots S)) (f : a.Fits (F.onSlots S)) :
    K.Before (a \ n.word) n.word := by
  refine Kit.before_word fun t ht => ?_
  obtain ⟨ta, tn⟩ := Finset.mem_sdiff.mp ht
  have : (F.onSlots S).Nonempty := by
    obtain ⟨c, hc, _⟩ := Finset.mem_image.mp (f.1 _ ta)
    exact ⟨c, hc⟩
  obtain ⟨u, hu⟩ := (marker_project p S).nonempty this
  rw [←Marker.score_of_mem K (marker_subset _ _ hu)]
  exact h.before _ (Finset.mem_sdiff.mpr ⟨ta, fun z => tn (marker_subset _ _ z)⟩) _ hu

lemma Node.join (w : Bisects s S T)
    (h : Node (s.onSlots S) x A (Slots.markers m S))
    (g : Node (s.onSlots T) y B (Slots.markers m T))
    (p : ∀ᶠ i in s.U.f, (m i).For s.F)
    (gate : ∀ᶠ i in s.U.f, s.Gate (m i)) :
    Node s (x+y) (fun i => A i ∪ B i) m where
  white := {
    supports := (h.white.supports.mono (Face.onSlots_subset ..)).add
      (g.white.supports.mono (Face.onSlots_subset ..))
    nonneg := add_nonneg h.white.nonneg g.white.nonneg
    positive := by
      intro r hr
      rcases Finset.mem_union.mp (w.cover hr) with z | z
      · obtain ⟨k, hk⟩ := h.white.positive r (by
          change r ∈ (s.F.onSlots S).slots
          rw [Face.slots_onSlots]; exact Finset.mem_inter.mpr ⟨hr, z⟩)
        exact ⟨k, add_pos_of_pos_of_nonneg hk (g.white.nonneg _)⟩
      · obtain ⟨k, hk⟩ := g.white.positive r (by
          change r ∈ (s.F.onSlots T).slots
          rw [Face.slots_onSlots]; exact Finset.mem_inter.mpr ⟨hr, z⟩)
        exact ⟨k, add_pos_of_nonneg_of_pos (h.white.nonneg _) hk⟩
  }
  approaches := (h.approaches.enlarge (Face.onSlots_subset ..)).union
    (g.approaches.enlarge (Face.onSlots_subset ..)) (h.disjoint g w.disjoint)
  allowed := (h.allowed.enlarge (.of_forall fun _ => le_rfl) (Face.onSlots_subset ..)).union
    (g.allowed.enlarge (.of_forall fun _ => le_rfl) (Face.onSlots_subset ..))
  marked := by
    have e := (p.and ((h.marked.and g.marked).and (h.allowed.fits.and g.allowed.fits)))
    filter_upwards [e] with i ei
    rcases ei with ⟨mi, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, fa, fb⟩
    refine ⟨⟨?_, ?_⟩, mi⟩
    · rw [←w.union mi.2.2, ←Marker.word_onSlots, ←Marker.word_onSlots]
      exact Finset.union_subset_union ha.subset hb.subset
    · rw [Finset.union_sdiff_distrib]
      exact (slots_fast mi ha fa).union_left (slots_fast mi hb fb)
  gate := gate
  spare := Buffered.union h.spare g.spare

/-! ## Eligibility at the terms in a lift call -/

namespace Call

variable {q : Call I} {z : Qty}

namespace Valid

variable (j : Valid q s S T x y)
include j

lemma delta_amber : Amber (s.onSlots S) x (q.delta S) (Slots.markers q.v S) :=
  ⟨j.increment.node_early (j.early.onSlots S)
      (j.inc_before.mono fun _ e => e.mono le_rfl (marker_subset ..)),
    j.plain.mono fun _ e => (Marker.plain _).union e⟩

lemma delta_payload : Payload (s.onSlots S) x (q.delta S) :=
  j.increment.mark_early (j.early.onSlots S)
    (j.inc_before.mono fun _ e => e.mono le_rfl (marker_subset ..))

lemma delta_lag :
    ∀ᶠ i in s.U.f, (s.K i).Before (q.delta S i) ((q.m i).onSlots S).word :=
  (j.finalMark.onSlots S).later _ j.delta_payload.usage.spare j.delta_payload.usage.valid

lemma full_node : Node (s.onSlots T) y (q.full T) (Slots.markers q.m T) :=
  j.satellite.node_final (j.finalMark.onSlots T)

lemma wide_node (h : Node (s.onSlots S) z A (Slots.markers q.m S))
    (d : ∀ᶠ i in s.U.f, Disjoint (A i) (q.delta S i)) :
    Node (s.onSlots S) (z+x) (fun i => A i ∪ q.delta S i) (Slots.markers q.m S) :=
  h.adjoin j.delta_payload d j.delta_lag

lemma wide_amber (h : Amber (s.onSlots S) z A (Slots.markers q.m S))
    (d : ∀ᶠ i in s.U.f, Disjoint (A i) (q.delta S i)) :
    Amber (s.onSlots S) (z+x) (fun i => A i ∪ q.delta S i) (Slots.markers q.m S) :=
  ⟨j.wide_node h.toNode d, (h.plain.and j.delta_amber.plain).mono fun _ e => e.1.union e.2⟩

lemma target (w : Bisects s S T) (h : Node (s.onSlots S) z A (Slots.markers q.m S))
    (d : ∀ᶠ i in s.U.f, Disjoint (A i) (q.delta S i)) :
    Node s (z+x+y) (fun i => A i ∪ q.extra S T i) q.m := by
  simp_rw [extra, ←Finset.union_assoc]
  exact (j.wide_node h d).join w j.full_node
    (j.finalMark.valid.mono fun _ e => e.1) j.finalMark.gate

lemma fresh (w : Bisects s S T) (h : Node (s.onSlots S) z A (Slots.markers q.m S))
    (d : ∀ᶠ i in s.U.f, Disjoint (A i) (q.delta S i)) :
    ∀ᶠ i in s.U.f, Disjoint (A i) (q.extra S T i) :=
  (d.and (h.disjoint j.full_node w.disjoint)).mono fun _ e => Finset.disjoint_union_right.mpr e

end Valid

namespace AmberCall

variable (j : AmberCall q s S T x y)
include j

lemma full_amber : Amber (s.onSlots T) y (q.full T) (Slots.markers q.m T) :=
  ⟨j.full_node, j.sat_plain.mono fun _ e => (Marker.plain _).union e⟩

lemma early_amber : Amber (s.onSlots T) y (q.earlySat T) (Slots.markers q.v T) :=
  ⟨j.satellite.node_early (j.early.onSlots T)
    (j.sat_before.mono fun _ e => e.mono le_rfl (marker_subset ..)),
    j.sat_plain.mono fun _ e => (Marker.plain _).union e⟩

lemma target_amber (w : Bisects s S T) (h : Amber (s.onSlots S) z A (Slots.markers q.m S))
    (d : ∀ᶠ i in s.U.f, Disjoint (A i) (q.delta S i)) :
    Amber s (z+x+y) (fun i => A i ∪ q.extra S T i) q.m :=
  ⟨j.target w h.toNode d,
    (h.plain.and (j.delta_amber.plain.and j.full_amber.plain)).mono fun _ e =>
      e.1.union (e.2.1.union e.2.2)⟩

end AmberCall

/-- Switch to a positive call, preserving both markers and increment. -/
lemma Valid.pare (j : Valid q s S T x y) :
    ∃ u : I → Tokens, (∀ᶠ i in s.U.f, Principal (q.sat i) (u i)) ∧
      AmberCall { q with sat := u } s S T x y := by
  let h := j.satellite
  have a : ∀ᶠ i in s.U.f, ∃ ci, Principal (q.sat i) ci :=
    h.approaches.le.mono fun _ e => Tokens.has_principal (h.white.nonneg.trans e)
  obtain ⟨u, p⟩ := a.choice
  refine ⟨u, p, {
    finalMark := j.finalMark
    early := j.early
    increment := j.increment
    plain := j.plain
    satellite := {
      white := h.white
      usage := h.usage.mono (p.mono fun _ e => e.subset)
      approaches := h.approaches.congr (p.mono fun _ e => e.width.symm)
    }
    inc_before := j.inc_before
    sat_before := (j.sat_before.and p).mono fun _ e => e.1.mono e.2.subset le_rfl
    sat_plain := p.mono fun _ e => e.plain
  }⟩

end Call

lemma Amber.join (w : Bisects s S T)
    (h : Amber (s.onSlots S) x A (Slots.markers m S))
    (g : Amber (s.onSlots T) y B (Slots.markers m T))
    (p : ∀ᶠ i in s.U.f, (m i).For s.F)
    (gate : ∀ᶠ i in s.U.f, s.Gate (m i)) :
    Amber s (x+y) (fun i => A i ∪ B i) m :=
  ⟨h.toNode.join w g.toNode p gate, (h.plain.and g.plain).mono fun _ e => e.1.union e.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
