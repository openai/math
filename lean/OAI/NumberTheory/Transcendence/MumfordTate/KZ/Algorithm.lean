module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Codec
public import OAI.NumberTheory.Transcendence.Eff.StandardCode

/-!
# Main algorithm assembly

A generic engine to complete any of these relation algorithms.
Given a tuple of inputs, we ask to handle it in *some*
field of complex numbers admitting all basic operations, equality,
and relation oracles (over qbar). The field is specified by a
representation on ℂ (not everything has to be representable,
of course).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Relations


open Effective

set_option synthInstance.maxSize 1000

def engine [ERep ℂ] :=
  fieldOps ℂ ∧ₑ decEqE ℂ ∧ₑ (INPUT zs : List ℂ, PIOracle zs.get)

variable {α : Type}

def provide [ERep α] (decode : α → Option ℂ) :=
  INPUT xs : List α, SOME [ERep ℂ], engine ∧ₑ getE (xs.mapM decode)

/-- Arithmetic codec dependencies. -/
class BaseIO : Prop where
  parse : Can (INPUT b, coeffData (base b))
  printPoly :
    Can (ALL K : IntermediateField ℚ ℂ, coeffData K ⟶ₑ
      INPUT (n : ℕ) (ps : List (MvPolynomial (Fin n) K)),
      FIND ts : List (PolyCode ComplexCode),
        (∀ p ∈ ts, ∀ t ∈ p, (decodeComplex t.2 : ℂ) ∈ K) ∧
        ts.map (decodePoly (decodeIn K) n) = ps)

section
variable [PIAPI] [BaseIO]

theorem can_correct :
    Can (ALL [ERep ℂ], engine ⟶ₑ INPUT b zs, FIND a, Correct (base b) zs a) := by
  classical
  eff_intro _ _ b zs
  eff_have := BaseIO.parse b
  · eff
  eff_have := PIAPI.coord _ zs.get
  · eff
  eff_have := PIAPI.indep _ zs.get _ zs.get (base b)
  iterate 5 eff
  eff_obtain ps hp := PIAPI.oracle _ zs.get _ zs.get (base b)
  iterate 5 eff
  eff_obtain ts ht := BaseIO.printPoly (base b) _ ps
  iterate 3 eff
  eff_use (ts, decide (Function.Injective zs.get),
    decide (AlgebraicIndependent (base b) zs.get))
  · eff
  · simp only [Correct, ht.2, decide_eq_true_eq, iff_self, and_true]
    exact ⟨ht.1, hp⟩

def ok (b : BaseCode) (zs : Option (List ℂ)) (out : Option Answer) : Prop :=
  match zs with
  | none => out = none
  | some y => ∃ a, out = some a ∧ Correct (base b) y a

theorem can_ok :
    Can (ALL [ERep ℂ], engine ⟶ₑ INPUT b zs, FIND out, ok b zs out) := by
  eff_intro _ _ b zs
  eff_destruct! zs with [] [ys]
  · eff_use none
    · eff
    · rfl
  · eff_obtain a ha := can_correct b ys
    iterate 3 eff
    eff_use some a
    · eff
    · exact ⟨_, rfl, ha⟩

theorem of_provide [ERep α] [Primcodable α] [StandardCode α]
    (decode : α → Option ℂ) (h : Can (provide decode)) : Algorithm decode := by
  have hc : Can (INPUT p : BaseCode × List α × List Expr,
      FIND out, ok p.1 ((p.2.1.mapM decode).bind fun x => p.2.2.mapM (eval x)) out) := by
    eff_intro p
    eff_obtain r := h p.2.1
    · eff
    eff_apply can_ok <;> eff
  obtain ⟨f, hf, hs⟩ := can_iff_computable.mp hc
  refine ⟨f, hf, fun b xs es => ?_⟩
  exact hs (b, xs, es)

end

/-! ## Application to period inputs -/

open scoped KZScope

lemma period_engine [KZPI] : Can engine := by
  eff_split
  · eff
  eff_split
  · eff
  eff_intro zs
  eff_apply KZPI.oracle
  · eff
  · eff_change INPUT i, getE (zs.get i)
    eff

theorem assemblyStepPeriodAlgorithm [PIAPI] [BaseIO] [KZRead] [KZPI] :
    PeriodAlgorithm := by
  apply of_provide
  eff_intro xs
  eff_use (inferInstance : ERep ℂ)
  eff_split
  · eff_apply period_engine
  · eff

end OAI.NumberTheory.Transcendence.KZ.Relations
