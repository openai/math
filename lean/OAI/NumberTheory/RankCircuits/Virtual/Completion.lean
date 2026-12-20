module

public import Mathlib.Topology.Algebra.LinearMapCompletion
public import OAI.NumberTheory.RankCircuits.Spectrum.Arena
public import OAI.NumberTheory.RankCircuits.Cash
public import Mathlib.Analysis.Normed.Module.Completion

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

universe u

/-- Action model without completeness or separatedness. -/
structure Room (S : Scene) (L : Type) (A : Type u) [NormedField L]
    [SeminormedCommRing A] [NormedAlgebra L A] where
  act : Action S L A
  contraction (F : Frame S) {U : Set F.M} (h : IsCell U) (a : A) : ‖act.e F U a‖ ≤ ‖a‖
  unit : ‖(1 : A)‖ ≤ 1
  power (a : A) (n : ℕ) (hn : 0 < n) : ‖a ^ n‖ = ‖a‖ ^ n
  ultra (a b : A) : ‖a+b‖ ≤ max ‖a‖ ‖b‖

namespace Room

open UniformSpace Completion

variable {A : Type u} [SeminormedCommRing A] [NormedAlgebra L A]
  (P : Room S L A) {F : Frame S} {U : Set F.M}

def cut (F : Frame S) (U : Set F.M) : Completion A →L[L] Completion A :=
  if h : IsCell U then
    ((P.act.e F U).mkContinuous 1 (fun a => by rw [one_mul]; exact P.contraction F h a)).completion
  else 0

lemma cut_coe (h : IsCell U) (a : A) :
    P.cut F U a = ↑(P.act.e F U a) := by
  rw [cut, dite_eq_left h, ContinuousLinearMap.completion_apply_coe]
  rfl

lemma cut_univ (F : Frame S) (a : Completion A) : P.cut F univ a = a := by
  refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a; rw [P.cut_coe .univ, P.act.univ]

lemma cut_empty (F : Frame S) (a : Completion A) : P.cut F ∅ a = 0 := by
  refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a; rw [P.cut_coe .empty, P.act.empty, coe_zero]

lemma cut_add {x b} (h : IsCut U x b) (a) :
    P.cut F (U ∩ half x b) a + P.cut F (U ∩ half (-x) (-b)) a = P.cut F U a := by
  refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a; rw [P.cut_coe h.left,P.cut_coe h.flip.left, P.cut_coe h.cell, ← coe_add, P.act.cut F h]

lemma cut_inter {V} (h : IsCell U) (g : IsCell V) (a) :
    P.cut F U (P.cut F V a) = P.cut F (U ∩ V) a := by
  refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a; rw [P.cut_coe g,P.cut_coe h, P.cut_coe (h.inter g), P.act.inter F h g]

open scoped Pointwise in
lemma cut_mul {V W} (h : IsCell U) (g : IsCell V) (i : IsCell W) (j : U + V ⊆ W) (a b) :
    P.cut F W (P.cut F U a * P.cut F V b) = P.cut F U a * P.cut F V b := by
  refine induction_on₂ a b (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a b
  rw [P.cut_coe h, P.cut_coe g, ← coe_mul, P.cut_coe i, P.act.mul F h g i j
    (P.act.idempotent F h a) (P.act.idempotent F g b)]

lemma cut_cross {G V} (h : Tandem false F G U V) (a) :
    P.cut G V (P.cut F U a) = P.cut F U a := by
  refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  rw [P.cut_coe h.cell, P.cut_coe h.symm.cell, P.act.cross h (P.act.idempotent F h.cell a)]

def action : Action S L (Completion A) where
  e F U := (P.cut F U).toLinearMap
  univ := P.cut_univ
  empty := P.cut_empty
  cut _ _ _ _ h a := P.cut_add h a
  inter _ _ _ h g a := P.cut_inter h g a
  one F U h g := by
    change P.cut F U _ = _
    rw [← coe_one, P.cut_coe h, P.act.one F h g]
  one_zero F U h g := by
    change P.cut F U _ = _
    rw [← coe_one, P.cut_coe h, P.act.one_zero F h g, coe_zero]
  mul _ _ _ _ h g i j _ _ ha hb := by rw [← ha, ← hb]; exact P.cut_mul h g i j _ _
  cross h _ ha := by rw [← ha]; exact P.cut_cross h _

include P in
lemma ultra_complete (a b : Completion A) : ‖a+b‖ ≤ max ‖a‖ ‖b‖ := by
  refine induction_on₂ a b (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a b; rw [← coe_add, norm_coe,norm_coe,norm_coe]; exact P.ultra a b

include P in
lemma power_complete (a : Completion A) (n : ℕ) (hn : 0 < n) : ‖a ^ n‖ = ‖a‖ ^ n := by
  refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  have h : ((a^n:A):Completion A) = (a:Completion A)^n := map_pow coeRingHom a n
  rw [← h,norm_coe,norm_coe,P.power a n hn]

lemma norm_cut (h : IsCell U) (a : Completion A) : ‖P.cut F U a‖ ≤ ‖a‖ := by
  refine induction_on a (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a; rw [P.cut_coe h,norm_coe,norm_coe]; exact P.contraction F h a

def model : Model S L where
  A := Completion A
  ultra := ⟨by
    intro a b c
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
    simpa using P.ultra_complete (a-b) (b-c)⟩
  unit := by rw [← coe_one,norm_coe]; exact P.unit
  power := P.power_complete
  act := P.action
  contraction _ _ h a := P.norm_cut h a

variable {α : Type} (x : (α → L) →ₐ[L] A)

def eval : Word S L α → A
| .leaf f => x f
| .add v w => eval v + eval w
| .mul v w => eval v * eval w
| .cut F U _ w => P.act.e F U (eval w)

theorem realizes
    (hx : ∀ f c, 0 ≤ c → (∀ i, ‖f i‖ ≤ c) → ‖x f‖ ≤ c) :
    Realizable.{u} (fun w => ‖P.eval x w‖) := by
  let i : A →ₐ[L] Completion A :=
    { coeRingHom with commutes' := fun r => (algebraMap_def _ _ r).symm }
  let y : P.model.Symbol α :=
    ⟨i.comp x, fun f c hc hf => (norm_coe (x f)).le.trans (hx f c hc hf)⟩
  have h (w : Word S L α) : y.eval w = ((P.eval x w): Completion A) := by
    induction w with
    | leaf => rfl
    | add _ _ hv hw => rw [Model.Symbol.eval,hv,hw,eval,coe_add]; rfl
    | mul _ _ hv hw => rw [Model.Symbol.eval,hv,hw,eval,coe_mul]; rfl
    | cut _ _ hU _ hw => rw [Model.Symbol.eval,hw,eval]; exact P.cut_coe hU _
  exact ⟨_,y,fun w => by rw [h]; exact norm_coe _⟩

end Room
end OAI.NumberTheory.RankCircuits.Virtual
