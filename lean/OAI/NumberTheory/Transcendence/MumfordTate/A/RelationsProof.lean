module

public import OAI.NumberTheory.Transcendence.Eff.Matrix

public import OAI.NumberTheory.Transcendence.MumfordTate.A.Relations
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecRead
public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeometricTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Capture
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.GeometricDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.GammaAlgorithm

/-!
# Algorithms with mixed formats: proof

For the Geo entries we use the same reading/completion mechanism
as in `Codec.Run`, then `GeoByPeriod.of_made`. So we get kzFrac
and by an equality search can even translate into localized form.

For joint relations the Geo entries represent degree-zero monomials,
as do algebraic constants or other period-field inputs. Combine with
the monomials for Gamma values as in `GammaAlgorithm`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec.GeoRelations

open MumfordTate KZ Deep

set_option synthInstance.maxSize 1000

local instance : ERep Entry := ⟨fun x => x.input.task⟩

section Parsing

open scoped KZScope

lemma framed [GeneratorInput] (pp : PP) :
    Can (ALL x : Framed, (x.input pp).task ⟶ₑ
      ensureE (x.expr.Fits pp x.sys) (getE x.expr.tag ∧ₑ
        SOME [ERep x.i], nfData x.K ∧ₑ getE x.i.label ∧ₑ made (geoSeed pp) x.K x.sys)) := by
  eff_intro x input
  eff_have parts := can_unpair x.toProblem.input
    (require (x.expr.Fits pp x.sys) (x.expr.frames pp x.sys))
  · eff_apply input
  rw [task_require] at parts
  eff_obtain hx := parts eff_snd
  eff_split
  swap
  · exact hx
  eff_split
  · eff_apply Expr.can_tag x.K x.i x.expr eff_snd
    eff_apply can_unpair (.field x.K) x.expr.input eff_snd
    eff_apply parts eff_fst
  eff_have p := (Problem.parse pp) x.toProblem
  · eff
  eff_obtain r t ht := p eff_snd
  eff_use r
  eff_split
  · eff
  eff_split
  · eff
  eff_use t
  eff_split
  · eff
  eff_split
  · eff_apply decode (x.expr.frames pp x.sys) <;> eff
  · exact (ht _).mp hx

def Entry.Ok (x : Entry) : Prop :=
  x.expr.Fits comparisonPP x.sys ∧ Geometric comparisonPP x.K x.sys

lemma parse [KZPI] (geo : GeometricAlgorithmTheorem) :
    Can (INPUT x : Entry,
      ensureE x.Ok (getE x.expr.tag ∧ₑ getE x.inverse ∧ₑ getE x.value)) := by
  have := geo.1
  eff_intro (x,h)
  let ri := x.i.label.index x.row
  let ci := x.i.label.index x.col
  eff_have := can_unpair (x.toFramed.input comparisonPP) (.bool x.inverse ∧ₙ ri ∧ₙ ci)
  · eff_apply h
  eff_obtain hx (fr) := (framed comparisonPP) x.toFramed
  · eff
  eff_obtain r := fr eff_snd
  eff_have := decode (.bool x.inverse ∧ₙ ri ∧ₙ ci)
    (getE x.inverse ∧ₑ getE x.row ∧ₑ getE x.col)
  iterate 2 eff
  eff_have := can_label_finData _ x.i.label
  · eff
  eff_obtain hx' := geo.2.byPeriod.of_made x.K _ x.sys
  iterate 3 eff
  eff_have : getE x.sys.P
  · eff_apply can_GL_of_val
    · eff
    eff_change INPUT i j, kzFrac (x.sys.P.val i j)
    eff
  eff_split
  · unfold Entry.value
    eff
  · exact ⟨hx,hx'⟩

end Parsing

section Localization

open scoped Real

lemma clears (hp : (π : ℂ) ∈ periodRing) (z : ℂ) (hz : z ∈ localized) :
    ∃ n : ℕ, (π : ℂ) ^ n * z ∈ periodRing := by
  let S := {x : ℂ | ∃ n : ℕ, (π : ℂ) ^ n * x ∈ periodRing}
  have inc : (periodRing : Set ℂ) ⊆ S := fun x hx => ⟨0, by simpa using hx⟩
  let T : Subalgebra qbar ℂ :=
    { carrier := S
      mul_mem' := by
        rintro x y ⟨m,hx⟩ ⟨n,hy⟩
        refine ⟨m+n, ?_⟩
        rw [pow_add, mul_mul_mul_comm]
        exact mul_mem hx hy
      add_mem' := by
        rintro x y ⟨m,hx⟩ ⟨n,hy⟩
        refine ⟨m+n, ?_⟩
        rw [pow_add, mul_add]
        exact add_mem (by rw [mul_comm (_^m),mul_assoc]; exact mul_mem (pow_mem hp _) hx)
          (by rw [mul_assoc]; exact mul_mem (pow_mem hp _) hy)
      algebraMap_mem' := fun x => inc (periodRing.algebraMap_mem x) }
  have : localized ≤ T := by
    refine sup_le (fun _ h => inc h) (Algebra.adjoin_le ?_)
    rintro _ rfl
    exact ⟨1, by simp [Real.pi_ne_zero]⟩
  exact this hz

lemma Entry.local_value (k : GeometricResult) (x : Entry) (hx : x.Ok) : x.value ∈ KZ.localized := by
  have h := k.onT comparisonPP x.K x.sys hx.2
  unfold Entry.value
  cases x.inverse
  · simpa [ev] using h.mem (MvPolynomial.X (true,x.row,x.col))
  · simpa [ev] using h.mem (MvPolynomial.X (false,x.row,x.col))

lemma raw_inverse [CellReverse] {K : IntermediateField ℚ ℂ} [NumberField K] {i : Idx}
    (e : Expr K i) (X : Sys K i) (r c : i)
    (h : e.Fits comparisonPP X) (h' : e.tag ≤ 1) :
    (X.P⁻¹).val r c ∈ periodRing := by
  cases e <;> simp [Expr.tag] at h'
  case rat A b =>
    unfold Expr.Fits at h
    subst X
    exact CellReverse.mem b r c
  case cell A b =>
    unfold Expr.Fits at h
    subst X
    exact CellReverse.mem b r c

open Relations

def ToFind (x : Entry) (a : ℕ × PeriodCode) : Prop :=
  period a.2 = some ((π : ℂ) ^ a.1 * x.value) ∧
  (x.inverse = true → x.expr.tag ≤ 1 → a.1 = 0)

lemma exists_local [CellReverse] (k : GeometricResult) (hp : PiPeriod) (c : Coverage)
    (x : Entry) (hx : x.Ok) : ∃ a, ToFind x a := by
  have repr := c.2.2.2.2
  by_cases h : x.inverse = true ∧ x.expr.tag ≤ 1
  · have mem := raw_inverse _ _ x.row x.col hx.1 h.2
    have : (π : ℂ) ^ 0 * x.value ∈ periodRing := by
      simpa [Entry.value, h.1] using mem
    obtain ⟨p, hp⟩ := (repr _).mp this
    exact ⟨(0,p),hp,fun _ _ => rfl⟩
  obtain ⟨n, hn⟩ := clears hp _ (x.local_value k hx)
  obtain ⟨p, hp⟩ := (repr _).mp hn
  exact ⟨(n,p),hp,fun j e => (h ⟨j,e⟩).elim⟩

open scoped KZScope

lemma find_local [CellReverse] [KZPI] [KZRead]
    (g : GeometricAlgorithmTheorem) (k : GeometricResult) (hp : PiPeriod) (c : Coverage) :
    Can (INPUT x, FIND a, ToFind x a) := by
  have api : Can (getE (π : ℂ)) := by
    obtain ⟨p, hp⟩ := (c.2.2.2.2 _).mp hp
    have pcode : Can (getE p) := by
      eff_apply StandardCode.can_at_encode
      eff
    eff_via (period p).getD 0
    · eff
    · rw [hp]; rfl
  eff_intro x
  eff_obtain hx := (parse g) x
  · eff
  eff_search
  · exact exists_local k hp c x hx
  · eff
  · unfold ToFind
    eff

lemma convert [CellReverse] [KZPI] [KZRead]
    (g : GeometricAlgorithmTheorem) (k : GeometricResult) (hp : PiPeriod) (c : Coverage) :
    Codec.Algorithm Entry.input Entry.localized := by
  apply algorithm
  eff_intro x h
  eff_obtain a ha := (find_local g k hp c) x
  · eff_apply h
  simp only [Entry.localized,task_provide,task_require]
  eff_use a.1
  eff_use a.2
  eff_split
  · eff_apply can_pair
    · eff
    eff_apply encode (getE a.2)
    · eff_apply (codec_standard PeriodCode)
    · eff
  · exact ha

end Localization

lemma codec_atom : Can (ALL z : Atom, codec (input z) (getE z)) := by
  let fmt : Atom → Format := Sum.elim Format.standard Entry.input
  eff_intro z
  rw [show input z = (.bool z.isRight ∧ₙ fmt z) from by cases z <;> rfl]
  eff_apply codec_intro
  · eff_intro _
    eff_have h := can_unpair (.bool z.isRight) (fmt z)
    · eff
    eff_have := decode (.bool z.isRight) (getE z.isRight)
    · eff
    · eff
    eff_cases e : z.isRight
    · eff
    · obtain _|x := z
      · contradiction
      eff_have : getE x
      · eff_apply h eff_snd
      eff
    · obtain x|_ := z
      · eff_have : getE x
        · eff_apply decode (.standard x)
          · eff_apply (codec_standard Plain)
          · eff_apply h eff_snd
        eff
      contradiction
  · eff_intro _
    eff_destruct! z with [x] [x]
    · eff_apply can_pair
      · eff_apply encode (getE false)
        · eff_apply codec_bool false
        · eff
      eff_apply encode (getE x)
      · eff_apply (codec_standard Plain) x
      · eff
    · eff_apply can_pair
      · eff_apply encode (getE true)
        · eff_apply codec_bool true
        · eff
      eff_change getE x
      eff

local instance : ERep ℕ+ := ⟨fun n => getE n.val⟩

def gammaPart : Atom → Option Gamma.Input
  | .inl (.inr (.inr g)) => some g
  | _ => none

@[local effect] lemma eff_part : Eff gammaPart := by
  unfold gammaPart
  eff_intro x
  eff_expand
  eff

def Covers (n : ℕ+) (x : Atom) : Prop :=
  ∀ g, gammaPart x = some g → Gamma.denom g ∣ (n : ℕ)

lemma denom : Can (INPUT xs : List Atom, FIND n, ∀ x ∈ xs, Covers n x) := by
  eff_intro xs
  eff_obtain n hn := Gamma.commonDenom (xs.filterMap gammaPart)
  · eff
  eff_use n
  · eff
  · intro x hx g hg
    exact hn g (List.mem_filterMap.mpr ⟨x,hx,hg⟩)

variable [KZPI]

open scoped KZScope in
lemma expressConstant :
    Can (ALL n, INPUT z : Option ℂ, FIND p : Option Gamma.Monom, p.map (Gamma.value n) = z) := by
  eff_intro n z
  eff_destruct! z with [] [x]
  · eff_use none
    · eff
    · rfl
  · eff_obtain w hw := KZPI.lift x
    · eff_change getE x
      eff
    eff_use some (w,0)
    · eff
    · simp [Gamma.value,hw]

variable [KZAPI] [KZRead] [ESATheory] (geo : GeometricAlgorithmTheorem)
include geo

open scoped KZScope in
lemma expressOne :
    Can (INPUT n x, ALL _ : Covers n x, FIND p : Option Gamma.Monom,
      p.map (Gamma.value n) = value x) := by
  eff_intro n x
  eff_destruct! x with [x] [x]
  · rw [value]
    eff_destruct! x with [x] [x]
    · eff_intro _
      rw [plain]
      eff_apply expressConstant
      eff
    · eff_destruct! x with [x] [x]
      · eff_intro _
        rw [plain]
        eff_apply expressConstant
        eff
      · eff_intro h
        rw [plain]
        eff_apply Gamma.expressOne n x (h x rfl) <;> eff
  · eff_intro _
    rw [value]
    eff_obtain _ := (parse geo) x
    · eff
    eff_apply expressConstant
    eff

-- As in Gamma.express, now on mixed inputs.
lemma express :
    Can (INPUT (n : ℕ+) (xs : List Atom), ALL _ : ∀ x ∈ xs, Covers n x,
      FIND ps : Option (List Gamma.Monom),
        ps.map (List.map (Gamma.value n)) = xs.mapM value) := by
  eff_intro n
  eff_list_induction x xs ih
  · eff_intro _
    eff_use some []
    · eff
    · rfl
  · eff_intro h
    eff_obtain p hp := (expressOne geo) n x (h x (by simp))
    iterate 2 eff
    eff_obtain ps hps := ih (fun y hy => h y (by simp [hy]))
    eff_use p.bind fun p => ps.map (p :: ·)
    · eff
    · rw [List.mapM_cons, ← hp, ← hps]
      cases p <;> cases ps <;> rfl

open Relations

variable [Gamma.QbarRing] [PIAPI] (r : Gamma.Result)
include r

lemma provision :
    Can (INPUT xs : List Atom, SOME [ERep ℂ], engine ∧ₑ getE (xs.mapM value)) := by
  eff_intro xs
  eff_obtain n hn := denom xs
  · eff
  eff_obtain ps hps := (express geo) n xs hn
  iterate 2 eff
  eff_obtain e (h) := (Gamma.monom_engine r) n (ps.getD [])
  iterate 2 eff
  eff_use e
  eff_split
  · eff_apply h eff_fst
  rw [← hps]
  eff_destruct! ps with [] [ps]
  · simp; eff
  · simp
    simp only [Option.getD_some] at h
    eff

lemma joint [BaseIO] : Codec.Algorithm Question.input Question.answer := by
  apply algorithm
  eff_intro q h
  eff_have := decode q.input (getE q.base ∧ₑ getE q.tuple ∧ₑ getE q.requests)
  · unfold Question.input
    eff_apply codec_pair
    · eff_apply (codec_standard _)
    eff_apply codec_pair
    · eff_apply codec_list
      eff_apply codec_atom
    · eff_apply (codec_standard _)
  · eff_apply h
  eff_obtain e := (provision geo r) q.tuple
  · eff
  eff_obtain out hout := can_ok q.base
    ((q.tuple.mapM value).bind fun x => q.requests.mapM (eval x))
  iterate 3 eff
  simp only [Question.answer,task_provide,task_require]
  eff_use out
  eff_split
  · eff_apply encode (getE out)
    · eff_apply (codec_standard _)
    · eff
  · exact hout

theorem assemblyStepRelations [CellReverse] [BaseIO]
    (k : GeometricResult) (hp : PiPeriod) (c : Coverage) :
    Result where
  convert := convert geo k hp c
  joint := joint geo r

end OAI.NumberTheory.Transcendence.Effective.Codec.GeoRelations
