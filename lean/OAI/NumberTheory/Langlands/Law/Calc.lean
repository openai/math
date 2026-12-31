module

public import OAI.NumberTheory.Langlands.LawObservations
public import OAI.NumberTheory.Langlands.Law.Closed
import OAI.NumberTheory.Langlands.Law.Schur
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Elementary calculation with realizable laws

Interface `Calc` grants an easy direction of step realization, with
output stripped down to a bare representation, and hence a number of
elementary results on laws which don't require more advanced machinery
to state.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

/-- Basic law calculus input. -/
class Calc : Prop where
  represent {A C : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
      {L : TLaw C A} (h : Realizable L) :
    ∃ (B : Ac.{0}) (_ : Tensor B) (_ : Abel B) (_ : Measured B)
      (_ : TensorMeasured B) (j : TFun A B) (F : AF C B),
      j.toAF.Scales 1 ∧ L = observe F j.toAF

variable {A C D : Ac.{0}} [Tensor A] [Abel A] [Measured A]

theorem realizable_own (F : AF C A) : Realizable (own F) := by
  refine subset_closure ⟨BiChart.ofAF F, funext fun k => ?_⟩
  cases k with
  | tail | head => exact (own_mass ..).symm
  | identity => exact (own_rk ..).symm
  | add f g =>
    change (len A).rk (F.map (f+g) - (F.map f + F.map g)) = 0
    simp
  | comp =>
    simp only [BiChart.eval, BiChart.ofAF, TLaw.target, own_mass, F.map_aid]
    exact (schur_id_iff ..).mpr (F.map_seq ..).symm
  | test => rfl

variable [TensorMeasured A] [Calc] {L : TLaw C A} {S : ActionA C A}

namespace Realizable

open CategoryTheory.Langlands

theorem respectsSplit (h : Realizable L) : RespectsSplit L.rk := by
  obtain ⟨B, _, _, _, _, j, F, _, rfl⟩ := Calc.represent h
  constructor
  · intro Z X Y p i e f
    rw [observe_rk, observe_rk]
    exact ((len B).respectsSplit.map F).pre e _
  · intro X Y Z i p e f
    rw [observe_rk, observe_rk]
    exact ((len B).respectsSplit.map F).post e _

theorem nonneg (h : Realizable L) (t) : 0 ≤ L t := by
  obtain ⟨B, _, _, _, _, _, _, _, rfl⟩ := Calc.represent h
  exact (len B).rk_nonneg _

theorem le_src (h : Realizable L) (t : Test C A) :
    L t ≤ L.mass t.left.src * len A t.right.src := by
  obtain ⟨B, _, _, _, _, j, F, hj, rfl⟩ := Calc.represent h
  rw [observe_mass, ← hj.len_eq, ← len_tObj]
  exact (len B).rk_le_src _

theorem le_tgt (h : Realizable L) (t : Test C A) :
    L t ≤ L.mass t.left.tgt * len A t.right.tgt := by
  obtain ⟨B, _, _, _, _, j, F, hj, rfl⟩ := Calc.represent h
  rw [observe_mass, ← hj.len_eq, ← len_tObj]
  exact (len B).rk_le_tgt _

theorem rk_nonneg (h : Realizable L) {X Y : C} (f : Mor X Y) :
    0 ≤ L.rk f := h.nonneg _

theorem mass_nonneg (h : Realizable L) (X : C) : 0 ≤ L.mass X := h.rk_nonneg _

theorem iso (h : Realizable L) {n : ℕ} {p p' : Fmt C (Fin n)} {q q' : Fmt A (Fin n)}
    (e : Fmt.Iso p p') (d : Fmt.Iso q q') :
    L ⟨n,p,q⟩ = L ⟨n,p',q'⟩ := by
  obtain ⟨B, _, _, _, _, j, F, _, rfl⟩ := Calc.represent h
  exact (len B).respectsSplit.sq _ _
    (Fmt.pair_iso ((tensorBi B).pre F j.toAF) e d)

theorem pull_iso (h : Realizable L) {F G : AF D C} (e : AI F G) :
    L.pull F = L.pull G :=
  funext fun t => h.iso (.ofAI t.left e) (.refl _)

end Realizable

theorem Compatible.pull (h : Compatible S L) {T : ActionA D A} (F : AF D C)
    (e : BiAI (S.pre F (AF.id A)) (T.post F)) :
    Compatible T (L.pull F) :=
  ⟨h.realizable.pull F, h.balanced.pull h.realizable.respectsSplit F e⟩

theorem Compatible.modFun (h : Compatible S L) {T : ActionA D A} (F : T.ModFun S) :
    Compatible T (L.pull F) :=
  h.pull _ ⟨F.move, F.natural⟩

end OAI.NumberTheory.Langlands.Law

