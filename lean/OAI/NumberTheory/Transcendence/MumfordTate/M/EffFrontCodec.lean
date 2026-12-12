module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffExternal
public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ExternalProof

/-!
# Codec for Betti fronts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.External

open AlgebraicGeometry CategoryTheory Matrix
open Effective Codec Deep Groups Measurement Cell Trellis
open J.External (procedure)

local notation "cc" => algebraMap ℚ ℂ

variable (pp : PP)

lemma can_eval :
    Can (INPUT x : ℕ × ℕ, ALL (A : ETask) (_ : Solves A (ueval x.1 x.2)), A) :=
  (can_input_iff _).mpr ⟨_, partrec_ueval, fun _ _ h => h⟩

lemma codec_procedure :
    Can (ALL (α : Type*) [ERep α] (β : Type*) [ERep β] (p q : α → Format)
      (f : α → β),
      (ALL x, codec (p x) (getE x)) ⟶ₑ (ALL x, codec (q x) (getE (f x))) ⟶ₑ
        codec (procedure p q) (getE f)) := by
  eff_intro α _ β _ p q f _ _
  eff_apply codec_intro
  · eff_intro h x
    eff_apply decode (q x)
    · eff
    eff_obtain c hc := h
    eff_obtain i hi := encode (getE x) (p x)
    · eff
    · eff
    eff_apply can_eval (c,i)
    · obtain ⟨o,ho,hq⟩ := hc x i hi
      rw [ueval_spec]
      exact ⟨o,hq,Part.eq_some_iff.mpr ho⟩
    · eff
  · eff_intro _
    eff_apply J.External.can_procedure
    eff_intro x _
    eff_have := decode (p x) (getE x)
    · eff
    · eff
    eff_apply encode (getE (f x)) <;> eff

@[effect] lemma codec_base :
    Can (ALL B, codec (base B) (getE B)) := by
  eff_intro B
  eff_apply codec_pair
  · let p := B.line.d
    eff_apply codec_trans (getE (p.natDegree+1) ∧ₑ (INPUT i : Fin (p.natDegree+1), getE (p.coeff i)))
    · eff_apply codec_table_fin
      eff
    · eff_intro h
      eff_change getE p
      eff_apply Poly.can_of_coeff ℚ p (p.natDegree+1)
      · exact p.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
      · eff
      eff_intro i hi
      eff_apply h eff_snd ⟨i,hi⟩
      eff
    · eff_intro h
      eff_change getE p at h
      eff
  · eff

lemma codec_path :
    Can (ALL (B : L.Base) (p : Path B.anchor B.anchor),
      codec (table (.sum .unit .unit) fun j =>
        graph fun t => Sum.elim (fun _ => (p t).val.re) (fun _ => (p t).val.im) j)
        (getE p)) := by
  eff_intro B p
  eff_change codec _ (esaImpl p)
  unfold graph esaImpl eraw
  eff

@[effect] lemma codec_loop :
    Can (ALL (B : L.Base) (γ : B.Loop), codec (loop γ) (getE γ)) := by
  unfold loop
  eff_intro B γ
  eff_apply codec_find
  eff_intro p _
  eff_apply codec_path

local macro "LBL " n:ident k:ident ", " t:term : term =>
  `(ALL ($n:ident : Type) [DecidableEq $n] [Fintype $n] [ERep $n],
      INPUT $k:ident : Label $n, $t)

@[effect] lemma codec_basis :
    Can (LBL n k, ALL b, codec (basis k b) (getE b)) := by
  eff_intro n _ _ _ k b
  eff_apply codec_pair <;> eff

@[effect] lemma codec_front :
    Can (LBL n k, LBL F f, LBL I i, ALL (B : L.Base) (M : Front B n F I),
      codec (front k f i M) (getE M)) := by
  eff_intro n _ _ _ k F _ _ _ f I _ _ _ i B M
  eff_apply codec_pair
  · eff_apply codec_procedure <;> eff
  · eff

@[effect] lemma codec_subbasis :
    Can (LBL n k, LBL m l, ALL Z, codec (subbasis k l Z) (getE Z)) := by
  eff_intro n _ _ _ k m _ _ _ l Z
  eff_apply codec_pair <;> eff

lemma codec_paths :
    Can (LBL I i, ALL (B : L.Base) (n F : Idx) [ERep n] [ERep F] (M : Front B n F I),
      codec (paths i M) (Algorithm.pathList M)) := by
  unfold paths Algorithm.pathList
  eff

/-! Bootstrapping from sizes. -/

@[implicit_reducible] def rep (n : Idx) : ERep n := n.label.rep
attribute [local instance] rep

def indexData (n : Idx) : ETask := getE n.label ∧ₑ getE (EFI.of n)

lemma codec_indexData : Can (ALL n : Idx, codec (.nat n.label.n) (indexData n)) := by
  eff_intro n
  eff_apply codec_trans (getE n.label.n)
  · eff
  · eff_intro _
    eff_have := Label.can_from_size _ n.label
    · eff
    eff_split
    · eff
    eff_apply can_label_finData _ n.label
    eff
  · eff

def Request.task (r : Request) : ETask :=
  getE r.B ∧ₑ indexData r.n ∧ₑ indexData r.F ∧ₑ indexData r.I ∧ₑ getE r.value

lemma codec_Request : Can (ALL r : Request, codec r.data r.task) := by
  eff_intro r
  eff_apply codec_pair
  · eff
  eff_apply codec_pair_dependent
  · eff_apply codec_indexData
  eff_intro _
  eff_apply codec_pair_dependent
  · eff_apply codec_indexData
  eff_intro _
  eff_apply codec_pair_dependent
  · eff_apply codec_indexData
  eff

lemma codec_restrict :
    Can (ALL r : Restrict, codec r.input (r.toRequest.task ∧ₑ indexData r.m ∧ₑ getE r.b)) := by
  eff_intro r
  eff_apply codec_pair_dependent
  · eff_apply codec_Request
  eff_intro _
  eff_apply codec_pair_dependent
  · eff_apply codec_indexData
  eff

variable [EtaleAnFacts] (h : Algorithm.Algorithms pp)
include h

lemma loops (B : L.Base) (γ : B.Loop) : (loop γ).Admits := by
  exact (admits_iff_of_codec (by eff)).mpr (h.loops B γ)

lemma witnesses : Codec.Algorithm (fun r : Request => require r.value.Spans r.data)
    (fun r => paths r.I.label r.value) := by
  apply algorithm
  eff_intro r
  rw [task_require]
  eff_intro d
  eff_obtain hs := d
  eff_have := decode r.data r.task
  · eff_apply codec_Request
  · eff
  eff_apply encode (Algorithm.pathList r.value)
  · eff_apply codec_paths _ _ _ r.n r.F
    eff
  eff_apply h.paths r.B (.of r.n) (.of r.F) (.of r.I) r.value hs
  all_goals eff

lemma restrict : Codec.Algorithm Restrict.input Restrict.output := by
  apply algorithm
  eff_intro r _
  eff_have := decode r.input (r.toRequest.task ∧ₑ indexData r.m ∧ₑ getE r.b)
  · eff_apply codec_restrict
  · eff
  eff_obtain Z hZ := h.restrict r.B (.of r.n) (.of r.m) (.of r.F) (.of r.I) r.value r.b r.inj
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  simp only [Restrict.output, task_provide, task_require]
  eff_use Z
  eff_split
  · eff_apply encode (getE Z ∧ₑ getE (r.value.limitQuotient Z)) <;> eff
  · exact hZ

end OAI.NumberTheory.Transcendence.MumfordTate.M.External
