module

public import OAI.NumberTheory.Langlands.Meter.Law

/-!
# Reading label expressions as random variables

Given a label `p` (often a joint label), represent other labels on its
sample space. `p.Read m f` says `m` is represented by measurable `f`.
This supports concise proofs of label identities: represent expressions
compositionally (including `Read.prod`), then use `Read.eq_iff`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
  {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]

open Filter MeasurableSpace

variable (p : Meter α Ω)

@[simp] theorem map_id : p.map id measurable_id = p := by
  ext s hs
  rw [cell_map _ hs, preimage_id]

theorem map_map {f : Ω → S} {g : S → T} (hf : Measurable f) (hg : Measurable g) :
    (p.map f hf).map g hg = p.map (g ∘ f) (hg.comp hf) := by
  ext s hs
  rw [cell_map _ hs, cell_map _ hs, cell_map _ (hg hs), preimage_comp]

@[simp] theorem map_const (x : S) : p.map (fun _ ↦ x) measurable_const = const α x := by
  classical
  ext s hs
  rw [cell_map _ hs, cell_const _ _ hs]
  split
  · rw [preimage_const_of_mem (by assumption), cell_univ]
  · rw [preimage_const_of_notMem (by assumption), cell_empty]

@[simp] theorem const_map (x : S) (g : S → T) (hg : Measurable g) :
    (const α x).map g hg = const α (g x) := by
  classical
  ext s hs
  rw [cell_map _ hs, cell_const _ _ (hg hs), cell_const _ _ hs]
  simp

theorem map_congr {f f' : Ω → S} {hf : Measurable f} {hf' : Measurable f'}
    (h : f =ᵐ[p.measure] f') : p.map f hf = p.map f' hf' := by
  ext s hs
  rw [cell_map _ hs, cell_map _ hs]
  exact (p.cell_eq_iff (hf hs) (hf' hs)).mpr (h.preimage s)

/-- A representation of label `m` by the function `f` on the sample space of `p`. -/
structure Read (m : Meter α S) (f : Ω → S) : Prop where
  measurable : Measurable f
  map_eq : p.map f measurable = m

theorem read_map (f : Ω → S) (hf : Measurable f) : p.Read (p.map f hf) f := ⟨hf, rfl⟩

theorem read_self : p.Read p id := ⟨measurable_id, p.map_id⟩

theorem read_const (x : S) : p.Read (const α x) (fun _ ↦ x) := ⟨_, p.map_const x⟩

theorem read_fst (q : Meter α (S × T)) : q.Read q.fst Prod.fst := q.read_map ..

theorem read_snd (q : Meter α (S × T)) : q.Read q.snd Prod.snd := q.read_map ..

variable {p} {m : Meter α S} {n : Meter α T} {f : Ω → S}

theorem Joint.left (h : m.Joint n) : (m.prod n).Read m Prod.fst := ⟨_, h.fst_prod⟩

theorem Joint.right (h : m.Joint n) : (m.prod n).Read n Prod.snd := ⟨_, h.snd_prod⟩

namespace Read

variable (h : p.Read m f)
include h

theorem cell_eq {s} (hs : MeasurableSet s) : m.cell s = p.cell (f ⁻¹' s) := by
  rw [← h.map_eq, cell_map _ hs]

theorem measure_eq : m.measure = p.measure.map f := by rw [← h.map_eq, measure_map]

theorem law_eq : m.law = p.law.map f := by rw [← h.map_eq, law_map]

theorem ae_iff {P : S → Prop} (hP : MeasurableSet {s | P s}) :
    (∀ᵐ s ∂m.measure, P s) ↔ ∀ᵐ x ∂p.measure, P (f x) := by
  rw [h.measure_eq]
  exact ae_map_iff h.measurable.aemeasurable hP

theorem ae {P : S → Prop} (hP : ∀ᵐ s ∂m.measure, P s) : ∀ᵐ x ∂p.measure, P (f x) := by
  rw [h.measure_eq] at hP
  exact ae_of_ae_map h.measurable.aemeasurable hP

theorem push (F : RankHom α β) : (p.push F).Read (m.push F) f := by
  refine ⟨h.measurable, ?_⟩
  rw [← push_map, h.map_eq]

theorem trans {g : S → T} (hg : m.Read n g) : p.Read n (fun x ↦ g (f x)) := by
  change p.Read n (g ∘ f)
  refine ⟨hg.measurable.comp h.measurable, ?_⟩
  rw [← map_map p h.measurable hg.measurable,
    h.map_eq, hg.map_eq]

theorem map (g : S → T) (hg : Measurable g) :
    p.Read (m.map g hg) (fun x ↦ g (f x)) :=
  h.trans (m.read_map _ hg)

omit h in
theorem fst {q : Meter α (S × T)} {g} (hg : p.Read q g) :
    p.Read q.fst (fun x ↦ (g x).1) :=
  hg.trans q.read_fst

omit h in
theorem snd {q : Meter α (S × T)} {g} (hg : p.Read q g) :
    p.Read q.snd (fun x ↦ (g x).2) :=
  hg.trans q.read_snd

omit h in
theorem left {g} (hg : p.Read (m.prod n) g) (hj : m.Joint n) :
    p.Read m (fun x ↦ (g x).1) :=
  hg.trans hj.left

omit h in
theorem right {g} (hg : p.Read (m.prod n) g) (hj : m.Joint n) :
    p.Read n (fun x ↦ (g x).2) :=
  hg.trans hj.right

theorem eq {m' : Meter α S} {f'} (h' : p.Read m' f') (he : f =ᵐ[p.measure] f') : m = m' := by
  rw [← h.map_eq, ← h'.map_eq]
  exact p.map_congr he

private theorem joint_prod {g} (hg : p.Read n g) :
    m.Joint n ∧ p.Read (m.prod n) (fun x ↦ (f x, g x)) := by
  have hp := p.read_map _ (h.measurable.prodMk hg.measurable)
  have h₁ := hp.fst.eq h (.of_forall fun _ ↦ rfl)
  have h₂ := hp.snd.eq hg (.of_forall fun _ ↦ rfl)
  exact ⟨⟨_, h₁, h₂⟩, by rw [prod_unique h₁ h₂]; exact hp⟩

theorem joint {g} (hg : p.Read n g) : m.Joint n :=
  (h.joint_prod hg).1

theorem prod {g} (hg : p.Read n g) : p.Read (m.prod n) (fun x ↦ (f x, g x)) :=
  (h.joint_prod hg).2

theorem ae_eq [MeasurableEq S] {g} (hg : p.Read m g) : f =ᵐ[p.measure] g := by
  apply (h.prod hg).ae (P := fun x ↦ x.1 = x.2)
  rw [(h.prod h).ae_iff (measurableSet_eq_fun measurable_fst measurable_snd)]
  exact .of_forall fun _ ↦ rfl

theorem eq_iff [MeasurableEq S] {m' : Meter α S} {f'} (h' : p.Read m' f') :
    m = m' ↔ f =ᵐ[p.measure] f' := by
  refine ⟨?_, h.eq h'⟩
  rintro rfl
  exact h.ae_eq h'

end Read

theorem map_eq_iff [MeasurableEq S] {g : Ω → S} {hf : Measurable f} {hg : Measurable g} :
    p.map f hf = p.map g hg ↔ f =ᵐ[p.measure] g :=
  (p.read_map _ _).eq_iff (p.read_map _ _)

theorem joint_self (p : Meter α Ω) : p.Joint p := p.read_self.joint p.read_self

theorem Joint.symm (h : m.Joint n) : n.Joint m := h.right.joint h.left

theorem Joint.map_left (h : m.Joint n) (g : S → Ω) (hg : Measurable g) :
    (m.map g hg).Joint n :=
  (h.left.map g hg).joint h.right

theorem Joint.map_right (h : m.Joint n) (g : T → Ω) (hg : Measurable g) :
    m.Joint (n.map g hg) :=
  h.left.joint (h.right.map g hg)

theorem Joint.push_prod (h : m.Joint n) (F : RankHom α β) :
    (m.prod n).push F = (m.push F).prod (n.push F) := by
  symm
  exact prod_unique (by rw [fst_push, h.fst_prod]) (by rw [snd_push, h.snd_prod])

end OAI.NumberTheory.Langlands.Meter
