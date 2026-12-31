module

public import OAI.ArithmeticGeometry.Langlands.DiagFamily
public import OAI.NumberTheory.Langlands.KitFun.UltraFunctor

/-!
# Ultraproduct of repetition functors out of finite alphabets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.KitFun

open ArithmeticGeometry.Langlands

open Lab DiagFamily

variable {I : Type} (G : LabelFamily I)
  (g : ∀ i, KitFun finiteKit (G.K i))
  (ok : ∀ A, G.ok (fun i => g i A))

abbrev fromDiag : KitFun (fam G.U).kit G.kit :=
  ultra (fam G.U) G rfl g (by rintro _ ⟨A, rfl⟩; exact ok A)

/-- Takes each label to the ultraproduct of its images.
The ultraproduct carrier is `UFrame.Germ`. -/
def fromFinite : KitFun finiteKit G.kit :=
  (DiagFamily.diag G.U).seq (fromDiag G g ok)

local notation "P" => fromFinite G g ok

theorem fromFinite_map {A B} (f : Map A B) :
    (P A).Reps (P B) ((P).map f) (fun i => (g i).map f) :=
  ultra_map (F := fam G.U) (G := G) (g := g) rfl _
    (f := (DiagFamily.diag G.U).map f) (v := fun _ => f) (reps_map _ f)

theorem fromFinite_gate {A B} (f : Gate A B) :
    (P A).Reps (P B) ((P).gate f) (fun i => (g i).gate f) :=
  fromFinite_map G g ok f.toMap

theorem fromFinite_mul (A B) :
    ((P A).prod (P B)).Reps (P (A.prod B)) ((P).mul A B) (fun i => (g i).mul _ _) := by
  intro x
  let D := DiagFamily.diag G.U
  let E := fromDiag G g ok
  let y := fun i => (g i).mul _ _ (x i)
  -- The first pair map in the composition is definitionally represented by y.
  have hh : (E ((D A).prod (D B))).Reps _
      (E.map (D.pairMap A B))
      (fun i => (g i).map (.id _)) :=
    ultra_map (F := fam G.U) (G := G) (g := g) rfl _ (f := D.pairMap A B)
      (v := fun _ => .id _) (reps_pair _ A B)
  change E.map (D.pairMap A B) ((E _).cls y) = (E (D (A.prod B))).cls y
  erw [hh]
  refine congrArg _ (funext fun i => ?_)
  change (g i).map (.id (A.prod B)) (y i) = y i
  rw [map_id]
  rfl

end OAI.NumberTheory.Langlands.KitFun
