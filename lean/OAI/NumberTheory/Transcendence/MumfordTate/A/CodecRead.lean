module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecExpression
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecGeometryProof

/-!
# Reading expression codes as internal `GeoExpr.input`
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open Matrix MumfordTate Groups Deep

variable (pp : PP)

namespace Expr

variable {K : IntermediateField ℚ ℂ} {i : Idx}

/-- Reading result. Some internal representation of the root index,
its numbering, internal GeoExpr data, and conversion between its internal
and external frame data. -/
def parsed [NumberField K] (e : Expr K i) : ETask :=
  SOME [ERep i] (t : GeoExpr K (.of i)), ensureE (∀ X, e.Fits pp X ↔ t.Fits X)
    (getE i.label ∧ₑ finData i ∧ₑ t.input (geoSeed pp) ∧ₑ
      ALL X, codec (e.frames pp X) (t.frames X))

attribute [local instance] Object.rep

lemma decode_object_bases :
    Can (EFIELDFMT R cf, ALL [Algebra R ℂ]
      (K : IntermediateField ℚ ℂ)
      (i : Idx) [ERep i], getE i.label ⟶ₑ
      ALL (A : Object R) (r : A.Frames i),
      (.object cf A ∧ₙ .bases cf A.label i.label r).task ⟶ₑ
        cellSeed pp (algebraMap R ℂ) K (r.sys pp K)) := by
  eff_intro R _ _ cf _ _ _ K i _ _ A r _
  eff_have := can_unpair (.object cf A) (.bases cf A.label i.label r)
  · eff
  eff_have := decode (.object cf A) A.data
  · eff
  · eff
  eff_use displayCell A.cell
  eff_use A.degree
  eff_use r
  eff_split
  · eff_change cellData A.cell
    eff
  eff_split
  · eff
  eff_split
  · eff_apply decode (.bases cf A.label i.label r) (frameData r) <;> eff
  · rfl

local macro "Fields " K:ident ", " t:term : term =>
  `(ALL ($K:ident : IntermediateField ℚ ℂ) [NumberField $K],
    cellBaseData (algebraMap $K ℂ) ⟶ₑ $t)

lemma from_internal :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K]
      (i : Idx) [ERep i] (e : Expr K i) (t : GeoExpr K (.of i))
      (_ : ∀ X, e.Fits pp X ↔ t.Fits X),
      getE i.label ⟶ₑ t.input (geoSeed pp) ⟶ₑ
      (ALL X, codec (e.frames pp X) (t.frames X)) ⟶ₑ parsed pp e) := by
  eff_intro K _ i rep e t h _ _ _
  eff_have := can_label_finData _ i.label
  · eff
  eff_use rep
  eff_use t
  eff_split
  · eff
  · exact h

lemma start_input :
    Can (ALL (i : Idx) [ERep i] (n : ℕ) (payload : ETask),
      getE i.label ⟶ₑ getE n ⟶ₑ payload ⟶ₑ
        getE (EFI.of i) ∧ₑ getE n ∧ₑ payload) := by
  eff_intro i _ _ _ _ _ _
  eff_split
  · eff_apply can_label_finData _ i.label
    eff
  · eff

lemma can_rat :
    Can (Fields K, ALL (i : Idx) (A : Object ℚ) (r : A.Frames i),
      getE i.label.n ⟶ₑ (.object .rat A ∧ₙ .bases .rat A.label i.label r).task ⟶ₑ
      parsed pp (.rat (K := K) (i := i) A r)) := by
  eff_intro K _ _ i A r _ _
  let := i.label.rep
  eff_have := Label.can_from_size _ i.label
  · eff
  eff_have := (decode_object_bases pp) ℚ .rat K i A r
  · eff
  · eff
  · eff
  · eff
  eff_apply from_internal K i _ (.leaf (r.sys pp K))
  · simp [Fits, GeoExpr.Fits]
  · eff
  · rw [GeoExpr.input, GeoExpr.tag]
    eff_apply start_input i
    · eff
    · eff
    eff_use 0
    simp only [ite_eq_left]
    eff
  · simp only [frames, GeoExpr.frames]
    eff

lemma can_cell :
    Can (Fields K, ALL (i : Idx) (A : Object K) (r : A.Frames i),
      getE i.label.n ⟶ₑ (.object .coeff A ∧ₙ .bases .coeff A.label i.label r).task ⟶ₑ
      parsed pp (.cell (K := K) (i := i) A r)) := by
  eff_intro K _ _ i A r _ _
  let := i.label.rep
  eff_have := Label.can_from_size _ i.label
  · eff
  eff_have := (decode_object_bases pp) K .coeff K i A r
  · eff
  · eff
  · eff
  · eff
  eff_apply from_internal K i _ (.leaf (r.sys pp K))
  · simp [Fits, GeoExpr.Fits]
  · eff
  · rw [GeoExpr.input, GeoExpr.tag]
    eff_apply start_input i
    · eff
    · eff
    eff_use 1
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    eff
  · simp only [frames, GeoExpr.frames]
    eff

lemma can_tate : Can (Fields K, parsed pp (.tate (K := K))) := by
  eff_intro K _ _
  eff_apply from_internal K .unit _ (.leaf (tateSys.base bot_le))
  · simp [Fits, GeoExpr.Fits]
  · eff_change getE Label.unit
    eff
  · rw [GeoExpr.input, GeoExpr.tag]
    eff_apply start_input .unit
    · eff_change getE Label.unit
      eff
    · eff
    eff_use 2
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    eff_split
    · eff
    eff_split
    · eff
    · exact ⟨Equiv.refl _, rfl⟩
  · simp only [frames, GeoExpr.frames]
    eff

lemma can_unit : Can (Fields K, parsed pp (.unit (K := K))) := by
  eff_intro K _ _
  eff_apply from_internal K .unit _ .unit
  · simp [Fits, GeoExpr.Fits]
  · eff_change getE Label.unit
    eff
  · rw [GeoExpr.input, GeoExpr.tag]
    eff_apply start_input .unit
    · eff_change getE Label.unit
      eff
    · eff
    · eff
  · simp only [frames, GeoExpr.frames]
    eff

lemma can_sum :
    Can (Fields K, ALL (i j : Idx) (e : Expr K i) (f : Expr K j),
      parsed pp e ⟶ₑ parsed pp f ⟶ₑ parsed pp (.sum e f)) := by
  eff_intro K _ _ i j e f e' f'
  eff_obtain ri t ht := e'
  eff_obtain rj u hu := f'
  eff_have : getE (i.sum j).label
  · eff_change getE (i.label.sum j.label)
    eff
  eff_apply from_internal K (i.sum j) _ (t.sum u)
  · simp [Fits, GeoExpr.Fits, ht, hu]
  · eff
  · rw [GeoExpr.input, GeoExpr.tag]
    eff_apply start_input (i.sum j) <;> eff
  · simp only [frames, GeoExpr.frames, ht, hu]
    eff

lemma can_tens :
    Can (Fields K, ALL (i j : Idx) (e : Expr K i) (f : Expr K j),
      parsed pp e ⟶ₑ parsed pp f ⟶ₑ parsed pp (.tens e f)) := by
  eff_intro K _ _ i j e f e' f'
  eff_obtain ri t ht := e'
  eff_obtain rj u hu := f'
  eff_have : getE (i.prod j).label
  · eff_change getE (i.label.prod j.label)
    eff
  eff_apply from_internal K (i.prod j) _ (t.tens u)
  · simp [Fits, GeoExpr.Fits, ht, hu]
  · eff
  · rw [GeoExpr.input, GeoExpr.tag]
    eff_apply start_input (i.prod j) <;> eff
  · simp only [frames, GeoExpr.frames, ht, hu]
    eff

lemma can_dual :
    Can (Fields K, ALL (i : Idx) (e : Expr K i), parsed pp e ⟶ₑ parsed pp (.dual e)) := by
  eff_intro K _ _ i e h
  eff_obtain ri t ht := h
  eff_apply from_internal K i _ t.dual
  · simp [Fits, GeoExpr.Fits, ht]
  · eff
  · rw [GeoExpr.input, GeoExpr.tag]
    eff_apply start_input i <;> eff
  · simp only [frames, GeoExpr.frames, ht]
    eff

lemma can_sub :
    Can (Fields K, ALL (i j : Idx) (e : Expr K i) (b : Matrix i j ℚ),
      parsed pp e ⟶ₑ getE j.label.n ⟶ₑ
      (Format.matrix i.label j.label .rat b).task ⟶ₑ parsed pp (.sub e b)) := by
  eff_intro K _ _ i j e b h _ _
  eff_obtain ri t ht := h
  let := j.label.rep
  eff_have := Label.can_from_size _ j.label
  · eff
  eff_have := decode (.matrix i.label j.label .rat b) (getE b)
  · eff
  · eff
  eff_apply from_internal K j _ (GeoExpr.sub (j := .of j) t b)
  · simp [Fits, GeoExpr.Fits, ht, Mono, GeoExpr.Mono]
  · eff
  · rw [GeoExpr.input, GeoExpr.tag]
    eff_apply start_input j <;> eff
  · simp only [frames, GeoExpr.frames, ht]
    unfold dRMat GeoExpr.dRMat Mono GeoExpr.Mono
    eff

lemma can_quot :
    Can (Fields K, ALL (i j : Idx) (e : Expr K i) (b : Matrix j i ℚ),
      parsed pp e ⟶ₑ getE j.label.n ⟶ₑ
      (Format.matrix j.label i.label .rat b).task ⟶ₑ parsed pp (.quot e b)) := by
  eff_intro K _ _ i j e b h _ _
  eff_obtain ri t ht := h
  let := j.label.rep
  eff_have := Label.can_from_size _ j.label
  · eff
  eff_have := decode (.matrix j.label i.label .rat b) (getE b)
  · eff
  · eff
  eff_apply from_internal K j _ (GeoExpr.quot (j := .of j) t b)
  · simp [Fits, GeoExpr.Fits, ht, Epi, GeoExpr.Epi]
  · eff
  · rw [GeoExpr.input, GeoExpr.tag]
    eff_apply start_input j <;> eff
  · simp only [frames, GeoExpr.frames, ht]
    unfold dRMat GeoExpr.dRMat Epi GeoExpr.Epi
    eff

def depth : ∀ {i}, Expr K i → ℕ
  | _, .rat .. => 0
  | _, .cell .. => 0
  | _, .tate => 0
  | _, .unit => 0
  | _, .sum e f => e.depth + f.depth + 1
  | _, .tens e f => e.depth + f.depth + 1
  | _, .dual e => e.depth + 1
  | _, .sub e _ => e.depth + 1
  | _, .quot e _ => e.depth + 1

lemma unpack :
    Can (ALL (n t : ℕ) (f : Format), (.nat n ∧ₙ .nat t ∧ₙ f).task ⟶ₑ
      getE n ∧ₑ getE t ∧ₑ f.task) := by
  eff_intro n t f _
  eff_have h := can_unpair (.nat n) (.nat t ∧ₙ f)
  · eff
  rw [task_nat] at h
  eff_split
  · eff
  rw [← task_nat]
  eff_apply can_unpair
  eff

lemma unpack_tag :
    Can (ALL (n t : ℕ) (f : Format), (.nat n ∧ₙ .nat t ∧ₙ f).task ⟶ₑ
      getE n ∧ₑ getE t) := by
  eff_intro n t f _
  eff_have := unpack n t f
  · eff
  eff

lemma can_tag :
    Can (ALL (K : IntermediateField ℚ ℂ) (i : Idx) (e : Expr K i),
      e.input.task ⟶ₑ getE i.label.n ∧ₑ getE e.tag) := by
  eff_intro K i e
  rw [input.eq_def]
  eff_apply unpack_tag

lemma parse :
    Can (Fields K, ALL (i : Idx) (e : Expr K i), e.input.task ⟶ₑ parsed pp e) := by
  eff_intro K _ _
  eff_rec ih on i e => e.depth
  eff_intro inp
  eff_have ht := can_tag K i e
  · eff
  eff_cases h0 : e.tag = 0
  · eff
  · cases e <;> cases h0
    rw [input,tag] at inp
    eff_apply (can_rat pp)
    · eff
    · eff
    · eff_apply unpack i.label.n 0 _ eff_snd eff_snd
      eff
  eff_cases h1 : e.tag = 1
  · eff
  · cases e <;> cases h1
    rw [input,tag] at inp
    eff_apply (can_cell pp)
    · eff
    · eff
    · eff_apply unpack i.label.n 1 _ eff_snd eff_snd
      eff
  eff_cases h2 : e.tag = 2
  · eff
  · cases e <;> cases h2
    eff_apply (can_tate pp)
    eff
  eff_cases h3 : e.tag = 3
  · eff
  · cases e <;> cases h3
    eff_apply (can_unit pp)
    eff
  eff_cases h4 : e.tag = 4
  · eff
  · cases e <;> cases h4
    rename_i a b e f
    rw [input,tag] at inp
    eff_have := can_unpair e.input f.input
    · eff_apply unpack (a.sum b).label.n 4 _ eff_snd eff_snd
      eff
    eff_apply (can_sum pp)
    · eff
    · eff_apply ih
      · simp only [depth]; omega
      · eff
    · eff_apply ih
      · simp only [depth]; omega
      · eff
  eff_cases h5 : e.tag = 5
  · eff
  · cases e <;> cases h5
    rename_i a b e f
    rw [input,tag] at inp
    eff_have := can_unpair e.input f.input
    · eff_apply unpack (a.prod b).label.n 5 _ eff_snd eff_snd
      eff
    eff_apply (can_tens pp)
    · eff
    · eff_apply ih
      · simp only [depth]; omega
      · eff
    · eff_apply ih
      · simp only [depth]; omega
      · eff
  eff_cases h6 : e.tag = 6
  · eff
  · cases e <;> cases h6
    rw [input,tag] at inp
    eff_apply (can_dual pp)
    · eff
    eff_apply ih
    · simp only [depth]; omega
    eff_apply unpack i.label.n 6 _ eff_snd eff_snd
    eff
  eff_cases h7 : e.tag = 7
  · eff
  · cases e <;> cases h7
    rename_i j e b
    rw [input,tag] at inp
    eff_have := can_unpair e.input (.matrix j.label i.label .rat b)
    · eff_apply unpack i.label.n 7 _ eff_snd eff_snd
      eff
    eff_apply (can_sub pp)
    · eff
    · eff_apply ih
      · simp only [depth]; omega
      · eff
    · eff
    · eff
  eff_cases h8 : e.tag = 8
  · eff
  · cases e <;> cases h8
    rename_i j e b
    rw [input,tag] at inp
    eff_have := can_unpair e.input (.matrix i.label j.label .rat b)
    · eff_apply unpack i.label.n 8 _ eff_snd eff_snd
      eff
    eff_apply (can_quot pp)
    · eff
    · eff_apply ih
      · simp only [depth]; omega
      · eff
    · eff
    · eff
  eff_abort
  cases e <;> first
    | exact h0 rfl
    | exact h1 rfl
    | exact h2 rfl
    | exact h3 rfl
    | exact h4 rfl
    | exact h5 rfl
    | exact h6 rfl
    | exact h7 rfl
    | exact h8 rfl

end Expr

/-- Given an external code for `x`, we get number field data and
parse into internal `GeoExpr` format (see `Expr.parsed`).
Intended also for clients such as theorem E algorithms. -/
lemma Problem.parse [GeneratorInput] :
    Can (ALL x : Problem, x.input.task ⟶ₑ nfData x.K ∧ₑ x.expr.parsed pp) := by
  eff_intro x h
  eff_have := can_unpair (.field x.K) x.expr.input
  · eff_apply h
  eff_have := decode (.field x.K) (nfData x.K)
  · eff
  · eff
  eff_split
  · eff
  eff_apply Expr.parse
  · eff_apply GeneratorInput.base; eff
  · eff

end OAI.NumberTheory.Transcendence.Effective.Codec
