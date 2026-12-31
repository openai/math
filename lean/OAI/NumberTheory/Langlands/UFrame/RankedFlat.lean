module

public import OAI.NumberTheory.Langlands.FlattenEquiv
public import OAI.NumberTheory.Langlands.ULPlan.FlattenTensor
public import OAI.NumberTheory.Langlands.UFrame.Moves

/-! # Flattening ranked ultralimits -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter
open scoped Ac

universe u v w

variable {I : Type u} (U : UFrame I)

section

variable {J : I → Type v} (V : ∀ i, UFrame (J i)) (C : ∀ i, J i → Ac.{w})
variable [∀ i j, Abel (C i j)] [∀ i j, Measured (C i j)]
variable [Serre.Available.{max v w}]

local notation "P" => fun i => ranked (V i) (C i)
local notation "Q" => U.ranked (fun i => ULPlan.cat (P i))
local notation "S" => ranked (U.bind V) (fun ij => C (Sigma.fst ij) (Sigma.snd ij))

theorem ranked_flattening : (Q).BoundedFlattening P S where
  inner := Eventually.of_forall fun i x b hb hx =>
    ((V i).ranked_ok_iff (C i) x).mpr (((P i).mass_ne_top_iff _).mpr ⟨b, hb, hx⟩)
  outer := ranked_ok_iff _ _
  flat := ranked_ok_iff _ _
  row := Eventually.of_forall fun i X => by
    have e : (Q).weight i X = (P i).mass X.rep := (P i).ofReal_len X
    rw [e]
    exact (P i).tendsto_mass X.rep

variable [Serre.Available.{max u v w}]

/-- Flattening equivalence, strict on doubly indexed representatives. -/
@[instance_reducible]
def rankedFlat : AF (Q).cat (S).cat :=
  (Q).flatten P S (U.ranked_flattening V C).flattens

local notation "F" => U.rankedFlat V C

theorem rankedFlat_scales : (F).Scales 1 :=
  (Q).flatten_scales ..

theorem rankedFlat_isEquiv : (F).IsEquiv :=
  (U.ranked_flattening V C).isEquiv

@[simp] theorem rep_rankedFlat (X : (Q).cat) (ij : Sigma J) :
    (F X).rep ij = (X.rep ij.1).rep ij.2 := rfl

theorem rankedFlat_map (X Y : (Q).cat) (f) :
    (F).map ((Q).double P X Y f) = (S).map (F X) (F Y) (fun ij => f ij.1 ij.2) :=
  (Q).flatten_map ..

theorem rankedFlat_sub (X : (Q).cat) (s) :
    (F).sub ((Q).doubleSub P X s) = (S).sub (F X) (fun ij => s ij.1 ij.2) :=
  (Q).flatten_sub ..

variable [∀ i j, Tensor (C i j)] [∀ i j, TensorMeasured (C i j)]

@[instance_reducible]
def rankedFlatT : TFun (Q).cat (S).cat :=
  (Q).flattenT P S (U.ranked_flattening V C).flattens

theorem rankedFlatT_toAF : (U.rankedFlatT V C).toAF = F := rfl

theorem rankedFlatT_strict : (U.rankedFlatT V C).Strict :=
  ⟨fun _ _ => IsoA.isRefl_refl _, IsoA.isRefl_refl _⟩

end

/-! ## The outer diagonal flattens to a reindexing -/

variable {J : Type v} (V : UFrame J) (C : J → Ac.{w})

@[instance_reducible]
def bindSndConst : (U.bind (fun _ => V)).Reindex V :=
  ⟨fun ij => ij.2, fun _ hs => U.eventually_bind.mpr (Eventually.of_forall fun _ => hs)⟩

variable [∀ j, Abel (C j)] [∀ j, Measured (C j)]
variable [Serre.Available.{max v w}] [Serre.Available.{max u v w}]

local notation "P" => V.ranked C

theorem rankedDiag_seq_flat :
    (U.rankedDiag (P).cat).seq (U.rankedFlat (fun _ => V) (fun _ => C)) =
      (U.bindSndConst V).ranked C := by
  refine (P).fun_ext (fun _ => rfl) ?_
  intro X Y f
  refine heq_of_eq ((U.rankedFlat_map (fun _ => V) (fun _ => C)
    (U.rankedDiag (P).cat X) (U.rankedDiag (P).cat Y) (fun _ => f)).trans ?_)
  exact ((U.bindSndConst V).ranked_map C X Y f).symm

theorem rankedDiagT_seq_flat [∀ j, Tensor (C j)] [∀ j, TensorMeasured (C j)] :
    (U.rankedDiagT (P).cat).seq (U.rankedFlatT (fun _ => V) (fun _ => C)) =
      (U.bindSndConst V).rankedT C :=
  ((U.rankedDiagT_strict (P).cat).seq (U.rankedFlatT_strict (fun _ => V) (fun _ => C))).ext
    ((U.bindSndConst V).rankedT_strict C) (U.rankedDiag_seq_flat V C)

end OAI.NumberTheory.Langlands.UFrame
