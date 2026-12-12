module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.ExternalSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Theorem
public import OAI.NumberTheory.Transcendence.MumfordTate.A.ExternalTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecRead
import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecSemantics
import OAI.NumberTheory.Transcendence.Eff.ZMod

/-! # External conversion -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.External

open Effective Codec Deep Matrix Groups

public lemma can_procedure :
    Can (ALL (α : Sort*) (inp outp : α → Format),
      (ALL x, (inp x).task ⟶ₑ (outp x).task) ⟶ₑ (procedure inp outp).task) := by
  obtain ⟨g,hg,he⟩ := closure_exists (partrec_feedNat
    (partrec_ueval.comp .fst (.const 0)) .snd).to₂
  obtain ⟨c,hc⟩ := exists_ueval hg.partrec
  refine ⟨Part.some (Encodable.encode c), ?_⟩
  intro α inp outp z hz
  rw [callE_some, ueval_encode]
  refine ⟨g z.num, ?_, hc _⟩
  intro x i hi
  rw [← ueval_spec, he, z.spec]
  have : Solves (outp x).task (feedNat z.out i) := by
    apply solves_feedNat
    intro w hw
    exact hz x w ⟨i,hi,hw⟩
  obtain ⟨o,ho,h⟩ := this
  exact ⟨o, Part.eq_some_iff.mp h, ho⟩

lemma can_entryLabel :
    Can (ALL (n : Type) [ERep n], INPUT l : Label n, getE (entryLabel l)) := by
  unfold entryLabel
  eff
attribute [local effect] can_entryLabel

/-! ### Components -/

lemma can_table :
    Can (ALL (i : Type) [ERep i], INPUT l : Label i,
      ALL f : i → Format, (INPUT j, (f j).task) ⟶ₑ (table l f).task) := by
  eff_intro i _ l f h
  eff_apply encode (INPUT j, (f j).task)
  · eff_apply codec_table
    · eff
    eff_intro j
    eff_apply codec_intro <;> eff
  · eff

lemma encode_adele : Can (ALL x, digits x ⟶ₑ (adele x).task) := by
  eff_intro x d
  eff_obtain a z (h) := d
  eff_obtain he (read) := h eff_snd
  rw [adele, task_provide]
  eff_use a
  eff_apply Codec.can_pair
  · eff
  rw [task_provide]
  eff_use z
  rw [task_require]
  eff_split
  · eff_apply can_procedure
    eff_intro k
    rw [task_nat, task_nat, ← getE_zmod_eq]
    eff_intro _
    eff_apply read (k : ℕ)
    eff
  · exact he

lemma encode_components :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      INPUT l : Label n,
      ALL (K : IntermediateField ℚ ℂ) (X : Sys K n),
        componentsTask X ⟶ₑ (components l X).task) := by
  eff_intro n _ _ _ l K X h
  eff_apply Codec.can_pair
  · eff_apply encode (nfData X.componentField) <;> eff
  eff_obtain r hr (d) := h eff_snd
  rw [task_provide]
  eff_use r
  rw [task_require]
  eff_split
  · eff_apply can_table
    · eff
    eff_intro i
    eff_have f := d eff_snd i
    · eff
    eff_apply Codec.can_pair
    · eff_apply can_procedure
      eff_intro x _
      eff_apply encode (getE ((r.σ i).val x))
      · eff
      eff_apply f eff_fst
      eff_apply decode (.coeff x) <;> eff
    · eff_apply can_table
      · eff
      eff_intro j
      eff_apply encode_adele
      eff_apply f eff_snd
      eff
  · exact hr

/-! ### Report -/

lemma codec_model :
    Can (ALL (n : Type) [ERep n], INPUT l : Label n, ALL G, codec (model l G) (getE G)) := by
  eff_intro n _ l G
  unfold model
  eff_change codec _ (getE G.eqns)
  eff
attribute [local effect] codec_model

lemma codec_cover :
    Can (ALL (n : Type) [ERep n], INPUT l : Label n,
      ALL (G : Model n) (c : Cover G), codec (cover l c) (getE c)) := by
  eff_intro n _ l G c
  unfold cover
  eff_change codec _ (getE c.m ∧ₑ getE c.H ∧ₑ getE c.loc)
  eff_apply codec_pair_dependent <;> eff
attribute [local effect] codec_cover

lemma codec_row :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      INPUT l : Label n, ALL (G : Model n) (c : Cover G),
        getE c.m ⟶ₑ ALL w : Row c, codec (row l w) (getE w)) := by
  eff_intro n _ _ _ l G c _ w
  unfold row
  eff_change codec _ ((getE w.B.val ∧ₑ getE w.B.inv) ∧ₑ getE w.centers)
  eff
attribute [local effect] codec_row

lemma codec_report :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      INPUT l : Label n, ALL r : Report n,
        codec (report l r) (getE r)) := by
  eff_intro n _ _ _ l r
  unfold report
  eff_apply codec_pair
  · eff
  eff_apply codec_pair_dependent
  · eff
  eff_intro h
  eff_have : getE r.cover.m
  · eff_apply h eff_fst
  eff
attribute [local effect] codec_report

lemma codec_exactImage :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      INPUT l : Label n,
      ALL (K : IntermediateField ℚ ℂ) [NumberField K] (X : Sys K n),
        codec (exactImage l X) (FIND r, CorrectFor X r)) := by
  unfold exactImage
  eff
attribute [local effect] codec_exactImage

/-! ### Conversion -/

lemma solve [GeneratorInput] {pp : PP} (h : J.Algorithm (geoSeed pp)) :
    Can (ALL x : Input pp,
      x.fmt.task ⟶ₑ (components x.i.label x.target).task ∧ₑ
        (ALL _ : Stable x.target, (exactImage x.i.label x.target).task)) := by
  eff_intro x i
  eff_have := Codec.can_unpair x.toProblem.input (.matrix x.i.label x.i.label .rat x.basis.val)
  · eff_apply i
  eff_have p := (Problem.parse pp) x.toProblem
  · eff
  eff_obtain r t ht := p eff_snd
  eff_have a := h x.K _ t x.basis x.sys ((ht _).mp x.fits)
  · eff
  · eff
  · eff_apply can_GL_of_val
    · eff
    eff_apply decode (.matrix x.i.label x.i.label .rat x.basis.val) <;> eff
  eff_split
  · eff_apply encode_components
    · eff
    eff_apply a eff_fst
  · eff_intro hs
    eff_apply encode (FIND r, CorrectFor x.target r)
    · eff
    eff_apply a eff_snd hs

public theorem external [GeneratorInput] {pp : PP} (e : ExternalA pp)
    (h : J.Algorithm (geoSeed pp)) : ExternalJ pp where
  input_admits _ := admits_pair (e.input _)
    (admits_table fun _ => admits_table fun _ => admits_rat _)
  components := by
    apply algorithm
    eff_intro x _
    eff_apply (solve h) x eff_fst
    eff
  image := by
    apply algorithm
    eff_intro x _
    eff_apply (solve h) x.val eff_snd x.prop
    eff

public theorem Theorem.assemblyStep [GeneratorInput]
    (e : A.ExternalTheorem) (j : J.Theorem) : Theorem :=
  external e j.algorithm

end OAI.NumberTheory.Transcendence.MumfordTate.J.External
