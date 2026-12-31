module

public import OAI.NumberTheory.Langlands.ImageTensor
public import OAI.NumberTheory.Langlands.SpoolLength

/-! Enlarge spooled wires to all arrows in a tensor realization. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open scoped Ac

variable {K C : Ac.{0}} [Tensor K] [Tensor C]
variable {I : Type} {U : UFrame I} {s : SpoolData K}

local notation "E" => U.spool fun _ => s

variable (G : TFun (U.spool fun _ => s) C)

def Plus (G : TFun (E) C) : Ac := G.toAF.Image

namespace Plus

instance : Tensor (Plus G) := G.imageTensor

def adapter : TFun (E) (Plus G) := G.toImageT

def full : TFun (Plus G) C := G.fromImageT

def atIx (X : Plus G) (i : I) : K := (show E from X).1 i

def vec (X Y : Plus G) (f : ∀ i, Mor (atIx G X i) (atIx G Y i)) : Mor X Y :=
  (adapter G).map (U.spoolMor (fun _ => s) X Y f)

def Local (G : TFun (E) C) : Prop :=
  ∀ (X Y : Plus G) (f g : ∀ i, Mor (atIx G X i) (atIx G Y i)),
    (∀ᶠ i in U.f, f i = g i) → vec G X Y f = vec G X Y g

theorem vec_id (X) : aid X = vec G X X (fun _ => aid _) :=
  ((adapter G).map_aid X).symm

theorem vec_seq (X Y Z f g) :
    vec G X Y f ≫ₐ vec G Y Z g = vec G X Z (fun i => f i ≫ₐ g i) :=
  ((adapter G).map_seq _ _).symm

theorem vec_tensor (X Y Z W f g) :
    vec G X Y f ⊗ₐ vec G Z W g =
      vec G (X ⊗ₒ Z) (Y ⊗ₒ W) (fun i => f i ⊗ₐ g i) :=
  G.tm_map _ _

theorem vec_assoc (X Y Z : Plus G) :
    (tAssoc X Y Z).hom = vec G ((X ⊗ₒ Y) ⊗ₒ Z) (X ⊗ₒ Y ⊗ₒ Z)
      (fun i => (tAssoc (atIx G X i) (atIx G Y i)
      (atIx G Z i)).hom) := rfl

theorem vec_left (X : Plus G) :
    (tLUnit X).hom = vec G (tUnit _ ⊗ₒ X) X (fun i => (tLUnit (atIx G X i)).hom) := rfl

theorem vec_right (X : Plus G) :
    (tRUnit X).hom = vec G (X ⊗ₒ tUnit _) X (fun i => (tRUnit (atIx G X i)).hom) := rfl

theorem vec_braid (X Y : Plus G) :
    (tBraid X Y).hom = vec G (X ⊗ₒ Y) (Y ⊗ₒ X)
      (fun i => (tBraid (atIx G X i) (atIx G Y i)).hom) := rfl

open scoped Classical in
def vecIso (h : Local G) (X Y : Plus G) (P : I → Prop)
    (f : ∀ i, P i → IsoA (atIx G X i) (atIx G Y i))
    (p : ∀ᶠ i in U.f, P i) : IsoA X Y where
  hom := vec G _ _ (fun i => if hi : P i then (f i hi).hom else 0)
  inv := vec G _ _ (fun i => if hi : P i then (f i hi).inv else 0)
  hom_inv := by
    rw [vec_id G, vec_seq]
    apply h
    filter_upwards [p] with i hi
    rw [dite_eq_left hi, dite_eq_left hi]
    exact IsoA.hom_inv _
  inv_hom := by
    rw [vec_id G, vec_seq]
    apply h
    filter_upwards [p] with i hi
    rw [dite_eq_left hi, dite_eq_left hi]
    exact IsoA.inv_hom _

end Plus
end OAI.NumberTheory.Langlands.Low
