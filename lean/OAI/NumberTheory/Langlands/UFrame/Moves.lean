module

public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.ULPlan.TensorFun
public import OAI.NumberTheory.Langlands.TensorStrict
import OAI.NumberTheory.Langlands.FunctorExt

/-!
# Diagonal and reindexing for ranked ultralimits

Both functors are exact and length-preserving. With TensorMeasured inputs
they preserve tensor strictly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter
open scoped Ac

universe u v w z

variable {I : Type u} {U : UFrame I}
variable [Serre.Available.{max u v}]


section

variable (U) (A : Ac.{v}) [Abel A] [Measured A]

local notation "P" => U.ranked (fun _ => A)

/-- Diagonal embedding (exact and faithful; not asserted full). -/
@[instance_reducible]
def rankedDiag : AF A (P).cat :=
  (P).into (fun _ => AF.id A)
    (fun X => ⟨len A X, Eventually.of_forall fun _ => le_rfl⟩)

@[simp] theorem rep_rankedDiag (X : A) (i : I) :
    (U.rankedDiag A X).rep i = X := rfl

theorem rankedDiag_map {X Y : A} (f : Mor X Y) :
    (U.rankedDiag A).map f =
      (P).map (U.rankedDiag A X) (U.rankedDiag A Y) (fun _ => f) := rfl

theorem rankedDiag_sub {X : A} (S : Sb X) :
    (U.rankedDiag A).sub S =
      (P).sub (U.rankedDiag A X) (fun _ => S) := by
  unfold AF.sub
  rw [rankedDiag_map, ← ULPlan.sub_range]
  exact (P).sub_congr _ fun _ => S.range_incl

theorem rankedDiag_scales : (U.rankedDiag A).Scales 1 := by
  refine AF.scales_one_iff.mpr ⟨?_, ?_⟩
  · apply ULPlan.into_exact
    exact Eventually.of_forall fun _ _ _ _ _ _ e => e
  · intro X
    exact tendsto_nhds_unique
      (U.ranked_transfers (fun _ => A) (U.rankedDiag A X)) tendsto_const_nhds

variable [Tensor A] [TensorMeasured A]

/-- Tensor diagonal. -/
@[instance_reducible]
def rankedDiagT : TFun A (P).cat :=
  (P).intoT (fun _ => TFun.id A)
    (fun X => ⟨len A X, Eventually.of_forall fun _ => le_rfl⟩)

theorem rankedDiagT_toAF : (U.rankedDiagT A).toAF = U.rankedDiag A := rfl

theorem rankedDiagT_mul (X Y : A) :
    (U.rankedDiagT A).mul X Y = IsoA.refl _ := rfl

theorem rankedDiagT_unit : (U.rankedDiagT A).unit = IsoA.refl _ := rfl

theorem rankedDiagT_strict : (U.rankedDiagT A).Strict :=
  ⟨fun _ _ => IsoA.isRefl_refl _, IsoA.isRefl_refl _⟩

end

namespace Reindex

variable {J : Type w} {V : UFrame J}
variable (r : V.Reindex U) (C : I → Ac.{v}) [∀ i, Abel (C i)] [∀ i, Measured (C i)]

local notation "P" => U.ranked C
local notation "Q" => V.ranked (fun j => C (r j))

omit [Serre.Available] in
theorem rankedPass : (P).Pass (Q) (fun j => (P).eval (r j)) := by
  refine (P).pass_reindex r (Q) (fun _ => rfl) ?_
  rintro x ⟨b,h⟩
  exact ⟨b, r.tendsto.eventually h⟩

variable [Serre.Available.{max w v}]

/-- Contravariant functoriality of ranked ultralimits. -/
@[instance_reducible]
def ranked : AF (P).cat (Q).cat :=
  (P).send (Q) (fun j => (P).eval (r j)) (r.rankedPass C)

@[simp] theorem rep_ranked (X : (P).cat) (j : J) :
    (r.ranked C X).rep j = X.rep (r j) := rfl

theorem ranked_map (X Y : (P).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (r.ranked C).map ((P).map X Y f) =
      (Q).map (r.ranked C X) (r.ranked C Y) (fun j => f (r j)) :=
  (P).send_eval_map r (Q) (r.rankedPass C) X Y f

theorem ranked_sub (X : (P).cat) (s : ∀ i, Sb (X.rep i)) :
    (r.ranked C).sub ((P).sub X s) =
      (Q).sub (r.ranked C X) (fun j => s (r j)) :=
  (P).send_eval_sub r (Q) (r.rankedPass C) X s

theorem ranked_scales : (r.ranked C).Scales 1 :=
  (P).send_scales (Q) _ _

variable [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]

/-- Tensor reindexing. -/
@[instance_reducible]
def rankedT : TFun (P).cat (Q).cat :=
  (P).sendT (Q) (fun j => (P).evalT (r j)) (r.rankedPass C)

theorem rankedT_toAF : (r.rankedT C).toAF = r.ranked C := rfl

theorem rankedT_mul (X Y : (P).cat) :
    (r.rankedT C).mul X Y = IsoA.refl _ := rfl

theorem rankedT_unit : (r.rankedT C).unit = IsoA.refl _ := rfl

theorem rankedT_strict : (r.rankedT C).Strict :=
  ⟨fun _ _ => IsoA.isRefl_refl _, IsoA.isRefl_refl _⟩

end Reindex

/-! ## Composition -/

variable {J : Type w} {V : UFrame J}

namespace Reindex

section

variable (U)
variable (C : I → Ac.{v}) [∀ i, Abel (C i)] [∀ i, Measured (C i)]

theorem ranked_id : (Reindex.id U).ranked C = AF.id (U.ranked C).cat := by
  refine (U.ranked C).fun_ext (fun _ => rfl) ?_
  intro X Y f
  exact heq_of_eq ((Reindex.id U).ranked_map C X Y f)

theorem rankedT_id [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)] :
    (Reindex.id U).rankedT C = TFun.id (U.ranked C).cat :=
  ((Reindex.id U).rankedT_strict C).ext (TFun.strict_id _) (ranked_id U C)

end

variable [Serre.Available.{max w v}] (r : V.Reindex U)

section

variable (A : Ac.{v}) [Abel A] [Measured A]

theorem rankedDiag_seq :
    (U.rankedDiag A).seq (r.ranked (fun _ => A)) = V.rankedDiag A := by
  refine AF.hext (fun _ => rfl) ?_
  intro X Y f
  exact heq_of_eq (r.ranked_map (fun _ => A) (U.rankedDiag A X) (U.rankedDiag A Y)
    (fun _ => f))

theorem rankedDiagT_seq [Tensor A] [TensorMeasured A] :
    (U.rankedDiagT A).seq (r.rankedT (fun _ => A)) = V.rankedDiagT A :=
  ((U.rankedDiagT_strict A).seq (r.rankedT_strict (fun _ => A))).ext
    (V.rankedDiagT_strict A) (r.rankedDiag_seq A)

end

variable {K : Type z} {W : UFrame K} [Serre.Available.{max z v}] (s : W.Reindex V)
variable (C : I → Ac.{v}) [∀ i, Abel (C i)] [∀ i, Measured (C i)]

theorem ranked_seq :
    (r.ranked C).seq (s.ranked (fun j => C (r j))) = (r.comp s).ranked C := by
  refine (U.ranked C).fun_ext (fun _ => rfl) ?_
  intro X Y f
  rewrite [AF.seq_map, r.ranked_map C, s.ranked_map (fun j => C (r j)), (r.comp s).ranked_map C]
  rfl

theorem rankedT_seq [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)] :
    (r.rankedT C).seq (s.rankedT (fun j => C (r j))) = (r.comp s).rankedT C :=
  ((r.rankedT_strict C).seq (s.rankedT_strict (fun j => C (r j)))).ext
    ((r.comp s).rankedT_strict C) (r.ranked_seq s C)

end OAI.NumberTheory.Langlands.UFrame.Reindex
