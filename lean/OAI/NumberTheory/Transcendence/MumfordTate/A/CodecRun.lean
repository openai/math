module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecRead
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecSpec
public import OAI.NumberTheory.Transcendence.Eff.GaloisSpec

/-!
# Conversion of geometric algorithm conclusions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open Matrix MumfordTate Groups

variable (pp : Deep.PP) [GeneratorInput]

omit [GeneratorInput] in
@[effect] lemma codec_equations :
    Can (EFIELDFMT R cf, ALL [Algebra R ℂ] (i : Idx) [ERep i],
      getE i.label ⟶ₑ ALL s : Set (GL i ℂ),
      codec (.equations cf s) (glEquations R s)) := by
  unfold Format.equations glEquations
  eff

@[effect] lemma codec_groups [EnumQbar] :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (i : Idx) [ERep i],
      nfData K ⟶ₑ getE i.label ⟶ₑ ALL X : Sys K i,
      codec (.groups X) (torsorAnswers X)) := by
  eff_intro K _ i _ _ _ X
  eff_have := GeneratorInput.base K
  · eff
  unfold Format.groups torsorAnswers
  eff

omit [GeneratorInput] in
@[effect] lemma codec_spanning :
    Can (ALL (R : Type) [Field R] [Algebra R ℂ] [ERep R] (cf : R → Format),
      (ALL x, codec (cf x) (getE x)) ⟶ₑ
      ALL (i : Idx) [ERep i], getE i.label ⟶ₑ
      ALL s, codec (.spanning cf (i := i) s) (linSpace R s)) := by
  unfold Format.spanning linSpace
  eff

omit [GeneratorInput] in
lemma encode_cocharacter :
    Can (ALL (K : IntermediateField ℚ ℂ) (i : Idx) [ERep i],
      getE i.label ⟶ₑ ALL X : Sys K i,
      muAnswer X ⟶ₑ (Format.cocharacter X).task) := by
  eff_intro K i _ _ X h
  eff_obtain wb hwb (w) := h
  eff_change getE wb.1 ∧ₑ getE wb.2.val ∧ₑ getE wb.2.inv at w
  simp only [Format.cocharacter, task_provide, task_require]
  eff_use wb
  eff_split
  · eff_apply can_pair
    · eff_apply encode (getE wb.1) <;> eff
    · eff_apply encode (getE wb.2.val) <;> eff
  · exact hwb

lemma complete (g : GeometricAlgorithm pp) : Algorithm Problem.input (Problem.completion pp) := by
  apply algorithm
  eff_intro x _
  eff_have p := (Problem.parse pp) x
  · eff
  eff_obtain r t ht := p eff_snd
  have hv : x.expr.Valid pp = t.Valid := by simp [Expr.Valid, GeoExpr.Valid, ht]
  eff_have ans := g.algorithm.completion x.K _ t
  · eff
  · eff
  unfold Problem.completion
  rw [hv]
  eff_apply can_conditional
  eff_split
  · eff
  eff_intro h
  eff_obtain X hX := ans eff_snd h
  simp only [task_provide, task_require]
  eff_use X
  eff_split
  · eff_apply encode (t.frames X) <;> eff
  · exact (ht _).mpr hX

lemma can_answers (g : GeometricAlgorithm pp) :
    Can (ALL x : Framed, (x.input pp).task ⟶ₑ
      SOME [ERep x.i], nfData x.K ∧ₑ getE x.i.label ∧ₑ geoAnswers x.K x.sys) := by
  eff_intro x input
  eff_have parts := can_unpair x.toProblem.input
    (require (x.expr.Fits pp x.sys) (x.expr.frames pp x.sys))
  · eff_apply input
  rw [task_require] at parts
  eff_obtain hx := parts eff_snd
  eff_have p := (Problem.parse pp) x.toProblem
  · eff
  eff_obtain r t ht := p eff_snd
  eff_use r
  eff_split
  · eff
  eff_split
  · eff
  eff_apply g.algorithm.answers
  · eff
  · eff
  eff_use t
  eff_split
  · eff
  eff_split
  · eff_apply decode (x.expr.frames pp x.sys) <;> eff
  · exact (ht _).mp hx

lemma compute [EnumQbar] (g : GeometricAlgorithm pp) :
    Algorithm (Framed.input pp) fun x => .groups x.sys ∧ₙ .cocharacter x.sys := by
  apply algorithm
  eff_intro x _
  eff_obtain r := (can_answers pp g) x
  · eff
  eff_apply can_pair
  · eff_apply encode (torsorAnswers x.sys) <;> eff
  · eff_apply encode_cocharacter <;> eff

lemma query (g : GeometricAlgorithm pp) :
    Algorithm
      (fun q : Query => q.toFramed.input pp ∧ₙ .spanning .rat q.subspace)
      (fun q => .tests q.sys q.subspace q.M q.prime) := by
  apply algorithm
  eff_intro q _
  eff_have := can_unpair (q.toFramed.input pp) (.spanning .rat q.subspace)
  · eff
  eff_obtain r (h) := (can_answers pp g) q.toFramed
  · eff
  eff_have s := h eff_snd eff_snd eff_snd eff_fst q.subspace
  · eff_apply decode (.spanning .rat q.subspace) <;> eff
  unfold Format.tests
  eff_apply can_pair
  · eff_have t := s eff_fst q.M q.actual
    eff_apply can_conditional
    eff_split
    · eff_apply t eff_fst
    eff_intro hm
    eff_apply encode (linSpace qbar (q.sys.dRSub q.subspace))
    · eff
    eff_apply t eff_snd hm
  · eff_have t := s eff_snd eff_fst q.prime
    eff_apply can_conditional
    eff_split
    · eff_apply t eff_fst
    eff_intro hm
    eff_apply encode (linSpace q.K (q.sys.dRSub q.subspace))
    · eff
    eff_apply t eff_snd hm

end OAI.NumberTheory.Transcendence.Effective.Codec
