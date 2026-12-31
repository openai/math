module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed.Refine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route.Stars
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Overlap

/-!
# Low-to-high links and high-to-low predecessors
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route

variable {V L ι κ : Type*}
variable {P : Route V L} {Q : Meshed L ι} {U : Meshed L κ}
variable {z z' : Q.Vert} {h h' : U.Vert} {v : V} {s : ℝ}

theorem Link.overlap (a : P.Link Q U z h v) (hq : Q.Good) :
    P.Overlap Q U z h v :=
  ⟨a.active, a.label, (hq.seg_pos _).hit.mono le_rfl a.inside⟩

theorem Overlap.link (a : P.Overlap Q U z h v) (cut : P.LowCut Q U) :
    P.Link Q U z h v := by
  refine ⟨a.active, a.label, a.hit.le_of_clear fun t ht => ?_⟩
  have c := cut v a.active h.1 _ (Seg.endpoint_shift.mp ht) z.1
  rw [sub_add_cancel] at c
  exact c

namespace Link

variable (a : P.Link Q U z h v)
include a

theorem symm_label : (P.frob v).symm (U.label h) = Q.label z :=
  (Equiv.symm_apply_eq _).mpr a.label.symm

theorem sub_mem (hs : s ∈ Q.seg z) : s - P.logP v ∈ U.seg h :=
  Seg.mem_shift.mp (Seg.mem_mono a.inside hs)

theorem unique (b : P.Link Q U z h' v) (hq : Q.Good) (hu : U.Good) : h = h' :=
  let hs := (hq.seg_pos z).lo_mem
  hu.unique ⟨_, a.sub_mem hs, b.sub_mem hs⟩ (a.label.symm.trans b.label)

theorem label_eq (b : P.Link Q U z' h v) : Q.label z = Q.label z' :=
  a.symm_label.symm.trans b.symm_label

end Link

variable {B : Side L}

/-- An entire predecessor cell fits in a low side, also by label. -/
structure Pred (P : Route V L) (B : Side L) (U : Meshed L κ)
    (h : U.Vert) (v : V) : Prop where
  active : v ∈ P.active
  label : (P.frob v).symm (U.label h) ∈ B.S
  inside : (U.seg h).shift (P.logP v) ≤ B.I

theorem Pred.add_mem (a : P.Pred B U h v) (hs : s ∈ U.seg h) :
    s + P.logP v ∈ B.I :=
  Seg.mem_mono a.inside (Seg.add_mem_shift.mpr hs)

theorem HighCut.pred (cut : P.HighCut B U)
    (hv : v ∈ P.active) (hl : (P.frob v).symm (U.label h) ∈ B.S)
    (hh : ((U.seg h).shift (P.logP v)).Hit B.I) :
    P.Pred B U h v :=
  ⟨hv, hl, hh.le_of_clear fun t ht => Seg.clear_shift.mpr (cut v hv t ht h.1)⟩

theorem Overlap.pred (a : P.Overlap Q U z h v)
    (hq : Q.Good) (cut : P.HighCut Q.toSide U) :
    P.Pred Q.toSide U h v := by
  refine cut.pred a.active ?_ (a.hit.symm.mono le_rfl (hq.seg_le z))
  rw [← a.label, Equiv.symm_apply_apply]
  exact Q.label_mem _

theorem Link.pred (a : P.Link Q U z h v)
    (hq : Q.Good) (cut : P.HighCut Q.toSide U) :
    P.Pred Q.toSide U h v :=
  (a.overlap hq).pred hq cut

theorem Pred.cover (a : P.Pred Q.toSide U h v) (hq : Q.Good) (cut : P.LowCut Q U)
    (hs : s ∈ (U.seg h).shift (P.logP v)) :
    ∃ z, P.Link Q U z h v ∧ s ∈ Q.seg z := by
  obtain ⟨z, hz, he⟩ := hq.cover (Seg.mem_mono a.inside hs) a.label
  have ho : P.Overlap Q U z h v :=
    ⟨a.active, (Equiv.eq_symm_apply _).mp he, s, hz, hs⟩
  exact ⟨z, ho.link cut, hz⟩

theorem Pred.exists_link (a : P.Pred Q.toSide U h v) (hq : Q.Good)
    (hu : U.Good) (cut : P.LowCut Q U) :
    ∃ z, P.Link Q U z h v :=
  let ⟨z, hz, _⟩ := a.cover hq cut (((hu.seg_pos h).shift _).lo_mem)
  ⟨z, hz⟩

/-- The linked low vertices partition a predecessor. -/
theorem Pred.partition (a : P.Pred Q.toSide U h v) (hq : Q.Good) (cut : P.LowCut Q U) :
    ((U.seg h).shift (P.logP v)).Partition fun z : {z // P.Link Q U z h v} => Q.seg z where
  pos z := hq.seg_pos z
  le z := z.property.inside
  cover hs :=
    let ⟨z, hz, g⟩ := a.cover hq cut hs
    ⟨⟨z, hz⟩, g⟩
  unique {z z'} hh := Subtype.ext (hq.unique hh (z.property.label_eq z'.property))

section stars

variable [Fintype V]
variable {g : L}

open Finset

theorem mem_lowStar : v ∈ P.lowStar B s g ↔
    v ∈ P.active ∧ s - P.logP v ∈ B.I ∧ P.frob v g ∈ B.S := by
  simp only [lowStar, mem_filter, mem_univ, true_and]

theorem mem_highStar : v ∈ P.highStar B s g ↔
    v ∈ P.active ∧ s + P.logP v ∈ B.I ∧ (P.frob v).symm g ∈ B.S := by
  simp only [highStar, mem_filter, mem_univ, true_and]

theorem mem_places : v ∈ P.places s ↔ v ∈ P.active ∧ P.logP v = s := by
  simp only [places, mem_filter, mem_univ, true_and]

theorem Link.mem_lowStar (a : P.Link Q U z h v) (hu : U.Good) (hs : s ∈ Q.seg z) :
    v ∈ P.lowStar U.toSide s (Q.label z) :=
  Route.mem_lowStar.mpr ⟨a.active, Seg.mem_mono (hu.seg_le _) (a.sub_mem hs),
    a.label.symm ▸ U.label_mem _⟩

theorem LowCut.mem_lowStar_iff (cut : P.LowCut Q U)
    (hu : U.Good) (hs : s ∈ Q.seg z) :
    v ∈ P.lowStar U.toSide s (Q.label z) ↔ ∃ h, P.Link Q U z h v := by
  constructor
  · intro g
    obtain ⟨hv, hmem, hl⟩ := mem_lowStar.mp g
    obtain ⟨h, hh, he⟩ := hu.cover hmem hl
    have ho : P.Overlap Q U z h v :=
      ⟨hv, he.symm, s, hs, Seg.mem_shift.mpr hh⟩
    exact ⟨h, ho.link cut⟩
  · rintro ⟨h, hh⟩
    exact hh.mem_lowStar hu hs

theorem Pred.mem_highStar (a : P.Pred B U h v) (hs : s ∈ U.seg h) :
    v ∈ P.highStar B s (U.label h) :=
  Route.mem_highStar.mpr ⟨a.active, a.add_mem hs, a.label⟩

theorem HighCut.mem_highStar_iff (cut : P.HighCut B U) (hs : s ∈ U.seg h) :
    v ∈ P.highStar B s (U.label h) ↔ P.Pred B U h v := by
  refine ⟨?_, fun a => a.mem_highStar hs⟩
  intro g
  obtain ⟨hv, hmem, hl⟩ := mem_highStar.mp g
  exact cut.pred hv hl ⟨_, Seg.add_mem_shift.mpr hs, hmem⟩

end stars

/-! ## Coherence -/

theorem coherent_label (P : Route V L) (Q : Meshed L ι) (U : Meshed L κ) :
    P.Coherent Q U Q.label :=
  fun {_ _ _ _} a b => a.label_eq b

theorem Coherent.comp {α β : Type*} {k : Q.Vert → α}
    (g : P.Coherent Q U k) (f : α → β) : P.Coherent Q U (f ∘ k) :=
  fun {_ _ _ _} a b => congrArg f (g a b)

/-- Cut high at shifts of all low ends. Used with a *coarser* low mesh. -/
structure BackCut (P : Route V L) (Q : Meshed L ι) (U : Meshed L κ) : Prop where
  high : P.HighCut Q.toSide U
  clear (v : V) : v ∈ P.active → ∀ i, ∀ t ∈ (Q.cell i).endpoints, U.Clear (t - P.logP v)

theorem BackCut.inside (cut : P.BackCut Q U) (a : P.Overlap Q U z h v) :
    (U.seg h).shift (P.logP v) ≤ Q.seg z :=
  a.hit.symm.le_of_clear fun t ht =>
    Seg.clear_shift.mpr (cut.clear v a.active z.1 t ht h.1)

variable {ι' : Type*} {Q' : Meshed L ι'} {p : Q.Vert → Q'.Vert}

theorem Overlap.coarsen_left (a : P.Overlap Q U z h v) (g : Q.Refines Q' p) :
    P.Overlap Q' U (p z) h v where
  active := a.active
  label := by rw [← g.label, a.label]
  hit := a.hit.mono (g.le _) le_rfl

theorem BackCut.coherent (cut : P.BackCut Q' U) (g : Q.Refines Q' p) :
    P.Coherent Q U p := by
  intro z z' h v a b
  apply g.eq_of_hit
  · exact (a.overlap g.good).hit.mono le_rfl (cut.inside ((b.overlap g.good).coarsen_left g))
  · rw [← g.label, a.label_eq b]

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route
