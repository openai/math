module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
public import OAI.NumberTheory.Transcendence.Groups.RSys.EquationDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex
import OAI.NumberTheory.Transcendence.Groups.Chevalley.Theorem

/-!
# Words suffice

In `Matrix`, `TensorExpr` permits ⊗, ⊕ and dualization in any order. But
every expression has the same evaluations (Type 0 rings) as a sum of words
in canonical format, up to permutation (depending just on the matrix shape). Proved by
the rules from `Reindex`, with an accumulator for efficiency (we don't need
a separate result multiplying two normal forms).

Consequently, in the tensor equations attached to an RSys, words suffice:
both the solution set and the set of equations are unchanged on restricting
to words.

See also `Normal` on generation *with subquotients*.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

namespace TensorExpr

/-- Word consisting of `a` copies of x, then `b` of x*, then the tensor unit. -/
def word (a b : ℕ) : TensorExpr :=
  (tens x)^[a] <| (tens x.dual)^[b] one

/-- Is a word in normal form. -/
def Normal (e : TensorExpr) : Prop :=
  ∃ a b, e = word a b

/-- Nonempty sum of words in normal form. -/
inductive NormalSum : TensorExpr → Prop
  | word {e} : Normal e → NormalSum e
  | plus {e f} : NormalSum e → NormalSum f → NormalSum (plus e f)

/-- There is a reindexing intertwining all evaluations (Type 0 rings). -/
def Permutes (e f : TensorExpr) : Prop :=
  ∀ (n : Type) [DecidableEq n] [Fintype n], ∃ k : e.idx n ≃ f.idx n,
    ∀ (R : Type) [CommRing R] (z : GL n R), glReindex k (e.eval z) = f.eval z

variable {e f g h : TensorExpr}

namespace Permutes

lemma refl : Permutes e e :=
  fun _ _ _ => ⟨.refl _, fun _ _ _ => rfl⟩

lemma symm (p : Permutes e f) : Permutes f e := by
  intro n _ _
  obtain ⟨k, hk⟩ := p n
  exact ⟨k.symm, fun _ _ _ => by rw [← hk, glReindex_symm_apply]⟩

lemma trans (p : Permutes e f) (q : Permutes f g) : Permutes e g := by
  intro n _ _
  obtain ⟨k, hk⟩ := p n
  obtain ⟨l, hl⟩ := q n
  exact ⟨k.trans l, fun _ _ _ => by rw [glReindex_trans, hk, hl]⟩

lemma plus (p : Permutes e f) (q : Permutes g h) :
    Permutes (e.plus g) (f.plus h) := by
  intro n _ _
  obtain ⟨k, hk⟩ := p n
  obtain ⟨l, hl⟩ := q n
  exact ⟨.sumCongr k l, fun _ _ _ => by rw [eval_plus, eval_plus, glReindex_sumCongr, hk, hl]⟩

lemma tens (p : Permutes e f) (q : Permutes g h) :
    Permutes (e.tens g) (f.tens h) := by
  intro n _ _
  obtain ⟨k, hk⟩ := p n
  obtain ⟨l, hl⟩ := q n
  exact ⟨.prodCongr k l, fun _ _ _ => by rw [eval_tens, eval_tens, glReindex_prodCongr, hk, hl]⟩

lemma comm : Permutes (e.tens f) (f.tens e) :=
  fun _ _ _ => ⟨.prodComm .., fun _ _ z => glReindex_prodComm (e.eval z) (f.eval z)⟩

lemma assoc : Permutes ((e.tens f).tens g) (e.tens (f.tens g)) :=
  fun _ _ _ => ⟨.prodAssoc ..,
    fun _ _ z => glReindex_prodAssoc (e.eval z) (f.eval z) (g.eval z)⟩

lemma left_comm : Permutes (e.tens (f.tens g)) (f.tens (e.tens g)) :=
  assoc.symm.trans ((comm.tens refl).trans assoc)

lemma one_tens : Permutes (one.tens e) e :=
  fun _ _ _ => ⟨.punitProd _, fun _ _ z => glReindex_punitProd (e.eval z)⟩

lemma plus_tens : Permutes ((e.plus f).tens g) ((e.tens g).plus (f.tens g)) :=
  fun _ _ _ => ⟨.sumProdDistrib ..,
    fun _ _ z => glReindex_sumProdDistrib (e.eval z) (f.eval z) (g.eval z)⟩

lemma tens_plus : Permutes (e.tens (f.plus g)) ((e.tens f).plus (e.tens g)) :=
  fun _ _ _ => ⟨.prodSumDistrib ..,
    fun _ _ z => glReindex_prodSumDistrib (e.eval z) (f.eval z) (g.eval z)⟩

lemma dual_plus : Permutes (e.plus f).dual (e.dual.plus f.dual) :=
  fun _ _ _ => ⟨.refl _, fun _ _ z => glDual_glSum (e.eval z) (f.eval z)⟩

lemma dual_tens : Permutes (e.tens f).dual (e.dual.tens f.dual) :=
  fun _ _ _ => ⟨.refl _, fun _ _ _ => rfl⟩

lemma dual_dual : Permutes e.dual.dual e :=
  fun _ _ _ => ⟨.refl _, fun _ _ _ => rfl⟩

lemma dual_one : Permutes one.dual one :=
  fun _ _ _ => ⟨.refl _, fun R _ _ => map_one (glDual (n := Unit) (R := R))⟩

end Permutes

lemma word_succ (a b : ℕ) : word (a+1) b = tens x (word a b) :=
  Function.iterate_succ_apply' ..

lemma word_zero_succ (b : ℕ) : word 0 (b+1) = tens x.dual (word 0 b) :=
  Function.iterate_succ_apply' ..

lemma Permutes.x_dual_tens_word (a b : ℕ) :
    Permutes (x.dual.tens (word a b)) (word a (b+1)) := by
  induction a with
  | zero => rw [word_zero_succ]; exact .refl
  | succ a ih =>
    rw [word_succ, word_succ]
    exact .trans .left_comm (.tens .refl ih)

def Normalizes (e : TensorExpr) : Prop :=
  ∃ f : TensorExpr, e.Permutes f ∧ f.NormalSum

lemma Normalizes.word (a b : ℕ) : (word a b).Normalizes :=
  ⟨_, .refl, .word ⟨a, b, rfl⟩⟩

lemma Normalizes.of_permutes (p : e.Permutes f) : f.Normalizes → e.Normalizes
  | ⟨_, q, t⟩ => ⟨_, p.trans q, t⟩

lemma Normalizes.plus : e.Normalizes → f.Normalizes → (e.plus f).Normalizes
  | ⟨_, p, s⟩, ⟨_, q, t⟩ => ⟨_, p.plus q, s.plus t⟩

/-- Induction invariant. -/
def ActsOnNormals (e : TensorExpr) : Prop :=
  ∀ ⦃g : TensorExpr⦄, g.Normalizes → (e.tens g).Normalizes

namespace ActsOnNormals

lemma of_permutes (p : e.Permutes f) (hf : f.ActsOnNormals) : e.ActsOnNormals :=
  fun {_} h => .of_permutes (.tens p .refl) (hf h)

lemma plus (he : e.ActsOnNormals) (hf : f.ActsOnNormals) : (e.plus f).ActsOnNormals :=
  fun {_} h => .of_permutes .plus_tens ((he h).plus (hf h))

lemma tens (he : e.ActsOnNormals) (hf : f.ActsOnNormals) : (e.tens f).ActsOnNormals :=
  fun {_} h => .of_permutes .assoc (he (hf h))

lemma of_word (h : ∀ a b, (e.tens (word a b)).Normalizes) : e.ActsOnNormals := by
  rintro _ ⟨_, p, t⟩
  refine .of_permutes (.tens .refl p) ?_
  clear p
  induction t with
  | word w =>
    obtain ⟨_, _, rfl⟩ := w
    exact h ..
  | plus _ _ u v => exact .of_permutes .tens_plus (u.plus v)

end ActsOnNormals

lemma actsOnNormals (e : TensorExpr) : e.ActsOnNormals ∧ e.dual.ActsOnNormals := by
  induction e with
  | x =>
    refine ⟨.of_word (fun a b => ?_), .of_word (fun a b => ?_)⟩
    · rw [← word_succ]
      exact .word ..
    · exact .of_permutes (.x_dual_tens_word a b) (.word ..)
  | one =>
    have p : one.ActsOnNormals := fun {_} => .of_permutes .one_tens
    exact ⟨p, .of_permutes .dual_one p⟩
  | plus _ _ i j => exact ⟨i.1.plus j.1, .of_permutes .dual_plus (i.2.plus j.2)⟩
  | tens _ _ i j => exact ⟨i.1.tens j.1, .of_permutes .dual_tens (i.2.tens j.2)⟩
  | dual _ i => exact ⟨i.2, .of_permutes .dual_dual i.1⟩

/-- Every expression evaluates like a sum of canonical words, up to reindexing. -/
theorem normalizes (e : TensorExpr) :
    ∃ f : TensorExpr, e.Permutes f ∧ f.NormalSum :=
  Normalizes.of_permutes (Permutes.comm.trans .one_tens).symm
    (e.actsOnNormals.1 (Normalizes.word 0 0))

variable {n : Type} [DecidableEq n] [Fintype n]

private lemma NormalSum.project (he : e.NormalSum) (i : e.idx n) :
    ∃ (f : TensorExpr) (p : f.idx n → e.idx n), f.Normal ∧ i ∈ Set.range p ∧
      ∀ z : GL n ℂ, CoordAction p (e.eval z).val (f.eval z).val := by
  induction he with
  | word w => exact ⟨_, id, w, ⟨_, rfl⟩, fun _ _ => rfl⟩
  | plus _ _ ih jh =>
    cases i with
    | inl i =>
      obtain ⟨f, p, w, ⟨j, rfl⟩, h⟩ := ih i
      exact ⟨f, Sum.inl ∘ p, w, ⟨j, rfl⟩, fun z => .trans .inl (h z)⟩
    | inr i =>
      obtain ⟨f, p, w, ⟨j, rfl⟩, h⟩ := jh i
      exact ⟨f, Sum.inr ∘ p, w, ⟨j, rfl⟩, fun z => .trans .inr (h z)⟩

/-- For every coordinate of every expression there is a coordinate selection
mapping to a word, retaining that coordinate and intertwining all complex evaluations. -/
lemma exists_word_projection (e : TensorExpr) (i : e.idx n) :
    ∃ (f : TensorExpr) (p : f.idx n → e.idx n), f.Normal ∧ i ∈ Set.range p ∧
      ∀ (z : GL n ℂ) (v), ((e.eval z).val *ᵥ v) ∘ p = (f.eval z).val *ᵥ (v ∘ p) := by
  obtain ⟨g, t, hg⟩ := e.normalizes
  obtain ⟨k, hk⟩ := t n
  obtain ⟨f, p, w, ⟨j, hj⟩, h⟩ := hg.project (k i)
  refine ⟨f, k.symm ∘ p, w, ⟨j, by simp [hj]⟩, fun z => ?_⟩
  refine CoordAction.trans (.of_equiv k.symm ?_) (h z)
  rw [← hk]
  intros
  rfl

end TensorExpr

namespace RSys

variable {n : Type} [DecidableEq n] [Fintype n]
variable {K : IntermediateField ℚ ℂ} {I : Type*} (X : RSys K I n)

/-- Coordinatewise transfer to an invariant on a word. -/
lemma exists_word_invariant {e : TensorExpr} {v} (hv : (X.eval e).IsInvariant v) (i : e.idx n) :
    ∃ (f : TensorExpr) (w : f.idx n → ℂ) (j : f.idx n), f.Normal ∧ (X.eval f).IsInvariant w ∧
      ∀ z : GL n ℂ, ((e.eval z).val *ᵥ v) i = ((f.eval z).val *ᵥ w) j := by
  obtain ⟨f, p, hw, ⟨j, rfl⟩, h⟩ := e.exists_word_projection i
  refine ⟨f, v ∘ p, j, hw, ?_, fun z => congrFun (h z v) j⟩
  refine isInvariant_iff_gen.mpr ⟨fun σ hs => congrArg (· ∘ p) (hv.rat σ hs), fun _ => ?_⟩
  rw [eval_gen, ← h, ← eval_gen, hv.fixed_gen]

/-- Limiting invariant tensors to words doesn't change even the set
of polynomial equations. More generally one may allow any class of
expressions containing the words. -/
theorem tensorEquations_words (L : Type*) [CommRing L] [Algebra L ℂ] (P : GL n ℂ)
    (C : TensorExpr → Prop) (hC : ∀ e : TensorExpr, e.Normal → C e) :
    tensorEquations L P (fun e => (X.eval e).IsInvariant) =
      tensorEquations L P (fun e v => C e ∧ (X.eval e).IsInvariant v) := by
  ext
  constructor
  · rintro ⟨e, v, hv, i, hp⟩
    obtain ⟨f, w, j, t, h, s⟩ := X.exists_word_invariant hv i
    exact ⟨f, w, ⟨hC _ t, h⟩, j, fun _ => by rw [hp, s, s]⟩
  · exact fun ⟨_, _, h, r⟩ => ⟨_, _, h.2, r⟩

/-- Limiting invariant tensors to words doesn't change the solution locus. -/
theorem tensorSolutions_words (P : GL n ℂ)
    (C : TensorExpr → Prop) (hC : ∀ e : TensorExpr, e.Normal → C e) :
    tensorSolutions P (fun e => (X.eval e).IsInvariant) =
      tensorSolutions P (fun e v => C e ∧ (X.eval e).IsInvariant v) := by
  ext
  refine ⟨fun h _ _ k => h _ _ k.2, fun H e v hv => ?_⟩
  funext i
  obtain ⟨f, w, _, t, h, s⟩ := X.exists_word_invariant hv i
  rw [s, s, H f w ⟨hC _ t, h⟩]

end RSys
end OAI.NumberTheory.Transcendence.Groups
