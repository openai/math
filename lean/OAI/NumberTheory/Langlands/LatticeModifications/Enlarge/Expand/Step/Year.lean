module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Step
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Tandem
public import OAI.NumberTheory.Langlands.UFrame.UltraDiag
public import OAI.NumberTheory.Langlands.UFrame.Moves

/-!
# Enlargement at a given year via step

Two examples:

* Diagonal.
* A general passive enlargement over common wires; the enlargement
  is into a step over a fixed category.

These are examples with old batteries placed in **constant** positions
within the system that allows all internally varying positions.
We provide the transports, so one can use `Expand.promote`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Step

open scoped Ac

variable {I : Type} (U : UFrame I)
  {H : Ac.{0}} [Abel H] [Tensor H] [Measured H] [TensorMeasured H]
  {S : Store} (B : ChartBook S)

theorem diag_bank {b} (hb : S.Bank b) :
    (U.store fun _ => S).Bank ((U.diagStore S).region b) :=
  (U.store_bank _ _).mpr (Filter.Eventually.of_forall fun _ => hb)

def diagChart : B.Morphism (book U fun _ => B) (U.diagStore S) where
  chart a _ := a
  loc _ := rfl

variable {B} {K : PackOn B H} (V : Amplified K) [Serre.Available.{0}]

abbrev diagPack :=
  pack (U := U) (fun _ => V.small)

def diagTransport : K.Transport (diagPack U V) (diagChart U B) (U.rankedDiagT H) where
  bat _ := .refl _
  join h := by
    change _ ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ aid _ ≫ₐ _
    erw [Mor.seq_aid, tMap_aid, Mor.aid_seq, Mor.aid_seq, pack_join]
    exact ULPlan.map_congr _ _ _ fun _ => joinRep_eq _ h
  ren {m a b} h := by
    change _ ≫ₐ aid _ = aid _ ≫ₐ _
    erw [Mor.seq_aid, Mor.aid_seq, pack_ren _ (m := fun _ => m)]
    exact ULPlan.map_congr _ _ _ fun _ => renRep_eq _ h

section diagonal

variable [V.w.Sound] (R : Stock.Step U (fun _ => V.w) (fun _ => V.scales))

abbrev diagAmp : Amplified (diagPack U V) :=
  amplified (fun _ => V) R

theorem feed_diag (a : B.Chart) {X Y}
    (f : Mor (K.bat a ⊗ₒ X) (K.bat a ⊗ₒ Y)) :
    (diagAmp U V R).feed (X := U.rankedDiag H X) (Y := U.rankedDiag H Y)
      (diagChart U B a) ((U.rankedDiag H).map f) =
      (U.rankedDiag V.w.C).map (V.feed a f) := by
  rw [UFrame.rankedDiag_map, UFrame.rankedDiag_map]
  exact feed_map (X := U.rankedDiag H X) (Y := U.rankedDiag H Y)
    (fun _ => V) R (diagChart U B a) (fun _ => f)

end diagonal

variable {A M : Ac} [Tensor A] [Tensor M] {u : TFun A M} {v : TFun A H}
    {J : PackOn B A}

/-- Extension agreeing on common wires. -/
def squareTransport (V : Amplified (J.after v))
    {F : TFun M (U.ranked fun _ => H).cat}
    (e : TI (v.seq (U.rankedDiagT H)) (u.seq F)) :
    (J.after u).Transport (diagPack U V) (diagChart U B) F :=
  comparePack ((forward J v).seq (diagTransport U V)) e

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Step
