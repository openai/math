module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecCell
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Seed
public import OAI.NumberTheory.Transcendence.Eff.Nonuniform

/-!
# Coverage and basis construction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open AlgebraicGeometry

-- This canonical choice of rep will let us bootstrap from dimension alone.
attribute [local instance] Object.rep

@[effect] lemma codec_bases' :
    Can (EFIELDFMT K cf, LCELL K A l, cellData A ⟶ₑ ALL (ι : Type) [ERep ι] (s : K →+* ℂ)
      (n : ℤ) (r : A.Frames s n ι),
      INPUT k : Label ι, codec (.bases cf l k r) (frameData r)) :=
  codec_bases

lemma encode_bases :
    Can (EFIELDFMT K cf, ALL [Algebra K ℂ] (A : Object K), A.data ⟶ₑ
      frameTask (algebraMap K ℂ) A.cell A.degree ⟶ₑ (Format.findBases cf A).task) := by
  eff_intro K _ _ cf _ _ _ A _ h
  eff_obtain m r (w) := h
  unfold Format.findBases
  rw [task_provide]
  eff_use m
  eff_apply can_pair
  · eff
  · rw [task_provide]
    eff_use r
    eff_apply encode (frameData r) <;> eff

lemma can_construct [GeneratorInput] :
    Can (ALL (K : Type) [Field K] [ERep K] [Algebra K ℂ] (cf : K → Format),
      cellBaseData (algebraMap K ℂ) ⟶ₑ
      (ALL x, codec (cf x) (getE x)) ⟶ₑ
      ALL A, (Format.object cf A).task ⟶ₑ (Format.findBases cf A).task) := by
  eff_intro K _ _ _ cf _ _ A _
  eff_have := decode (.object cf A) A.data
  · eff
  · eff
  eff_apply encode_bases K cf A
  · eff
  · eff
  · eff
  eff_apply GeneratorInput.construct
  all_goals eff

lemma can_base [GeneratorInput] :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K],
      (Format.field K).task ⟶ₑ cellBaseData (algebraMap K ℂ)) := by
  eff_intro K _ _
  eff_apply GeneratorInput.base
  eff_apply decode (.field K) <;> eff

lemma can_base_nf [GeneratorInput] (K : IntermediateField ℚ ℂ) [NumberField K] :
    Can (cellBaseData (algebraMap K ℂ)) := by
  eff_apply GeneratorInput.base
  eff_apply GeneratorInput.numberField

lemma eff_label {ι : Type*} (l : Label ι) : letI := l.rep; Eff l := by
  let := l.rep
  eff_apply Label.can_from_size
  eff

variable {K : Type} [Field K] [ERep K] [Algebra K ℂ] [CellEnum]

lemma can_object (h : Can (cellBaseData (algebraMap K ℂ))) (A : Object K) : Can A.data := by
  let s : SCell K := {
    obj := A.cell
    simple := ⟨_, A.label.equiv, rfl⟩ }
  have hc : Can (cellData A.cell) := Can.of_enumerate (by eff_apply CellEnum.cells; eff) s
  have hl : Eff A.label := eff_label A.label
  have hi : Eff A.degree := Can.of_enumerate (by eff) _
  eff

lemma displayable [GeneratorInput] (h : Can (cellBaseData (algebraMap K ℂ)))
    (cf : K → Format) (c : Can (ALL x, codec (cf x) (getE x))) :
    Displayable K cf where
  exists_display A := by
    obtain ⟨s,rfl⟩ := SCell.surj A
    exact ⟨Label.exists_label _, ⟨fun i => inferInstance⟩⟩
  object A := (admits_iff_of_codec (by eff)).mpr (can_object h A)
  bases A ι l b := by
    let := l.rep
    have hA := can_object h A
    have hcell : Can (cellData A.cell) := by eff
    have hl : Eff l := eff_label l
    have hfin : Can (finData ι) := by eff_apply can_label_finData ι l; eff
    let : Fintype ι := Fintype.ofEquiv _ l.equiv.symm
    exact (admits_iff_of_codec (by eff)).mpr (GeneratorInput.frames _ h _ hcell _ _ hfin b)

theorem Geometry.assemblyStep [GeneratorInput] : Geometry where
  rat := displayable GeneratorInput.rat _ (by eff)
  field F _ :=
    ⟨(admits_iff_of_codec (by eff)).mpr (GeneratorInput.numberField _),
     displayable (can_base_nf F) _ (by eff)⟩
  bases_rat := algorithm _ _ (by
    eff_apply can_construct ℚ .rat
    · eff_apply GeneratorInput.rat
    · eff)
  bases := algorithm _ _ (by
    eff_intro x _
    eff_have := can_unpair (.field x.K) (.object .coeff x.obj)
    · eff
    eff_apply can_construct x.K .coeff
    · eff_apply can_base; eff
    · eff
    · eff)

end OAI.NumberTheory.Transcendence.Effective.Codec
