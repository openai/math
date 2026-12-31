module
public import OAI.NumberTheory.Langlands.UFrame.Moves
public import OAI.NumberTheory.Langlands.ULPlan.Family

/-! Pointwise tensor functors on ranked ultraproducts. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac
open Filter

universe u v w
variable {I : Type u} (U : UFrame I)
  {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {D : I → Ac.{w}} [∀ i, Abel (D i)] [∀ i, Measured (D i)]

local notation "P" => U.ranked C
local notation "Q" => U.ranked D

theorem pass_ranked (F : ∀ i, AF (C i) (D i)) (h : ∀ i, (F i).Scales 1) :
    (P).PassFamily (Q) (fun i => i) F := by
  apply (P).pass_family (Q) _ _ tendsto_id
  · rintro x ⟨c,k⟩
    exact ⟨c,k.mono (fun i hi => le_trans (h i |>.len_eq _).le hi)⟩
  · exact Eventually.of_forall fun i => (h i).exact
  · exact Eventually.of_forall fun i X =>
      congrArg ENNReal.ofReal ((h i).len_eq X)

variable [Serre.Available.{max u v}] [Serre.Available.{max u w}]
  [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]
  [∀ i, Tensor (D i)] [∀ i, TensorMeasured (D i)]
  (F : ∀ i, TFun (C i) (D i)) (h : ∀ i, (F i).Scales 1)

@[instance_reducible]
def rankedFamilyT (h : ∀ i, (F i).Scales 1) : TFun (P).cat (Q).cat :=
  (P).sendT (Q) (fun i => ((P).evalT i).seq (F i)) (U.pass_ranked _ h)

local notation "G" => U.rankedFamilyT F h

@[simp] theorem rep_rankedFamily (X : (P).cat) (i) :
    (G X).rep i = F i (X.rep i) := rfl

theorem rankedFamily_scales : (G).Scales 1 :=
  (P).send_scales (Q) _ (U.pass_ranked _ h)

theorem rankedFamily_map (X Y : (P).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (G).map ((P).map X Y f) =
      (Q).map (G X) (G Y) (fun i => (F i).map (f i)) :=
  (P).sendFamily_map (Q) _ _ (U.pass_ranked _ h) X Y f

theorem rankedFamily_sub (X : (P).cat) (s : ∀ i, Sb (X.rep i)) :
    (G).sub ((P).sub X s) =
      (Q).sub (G X) (fun i => (F i).sub (s i)) :=
  (P).sendFamily_sub (Q) _ _ (U.pass_ranked _ h) X s

theorem rankedFamily_mul (X Y : (P).cat) :
    ((G).mul X Y).hom =
      (Q).map (G X ⊗ₒ G Y) (G (X ⊗ₒ Y))
        (fun i => ((F i).mul (X.rep i) (Y.rep i)).hom) := by
  change ((Q).iso _ _ _).hom = _
  rw [ULPlan.iso_hom]
  exact (Q).map_congr _ _ (fun i => by
    change _ ≫ₐ (F i).map (aid _) = _
    rw [AF.map_aid, Mor.seq_aid]; rfl)

theorem rankedFamily_unit :
    (G).unit.hom =
      (Q).map _ _ (fun i => (F i).unit.hom) := by
  change ((Q).iso _ _ _).hom = _
  rw [ULPlan.iso_hom]
  exact (Q).map_congr _ _ (fun i => by
    change _ ≫ₐ (F i).map (aid _) = _
    rw [AF.map_aid, Mor.seq_aid])

end OAI.NumberTheory.Langlands.UFrame
