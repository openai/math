module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Audit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Parallel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Folio

/-!
# Reefing the sail
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac

section
variable {N : Ac.{0}} [Abel N] [Tensor N] {X Y Z A B D : N}

def rig (X Y Z : N) : IsoA ((X ⊗ₒ Y) ⊗ₒ Z) ((X ⊗ₒ Z) ⊗ₒ Y) :=
  (tAssoc ..).trans <| ((IsoA.refl X).tensor (tBraid Y Z)).trans (tAssoc ..).symm

lemma rig_nat (f : Mor X A) (g : Mor Y B) (h : Mor Z D) :
    ((f ⊗ₐ g) ⊗ₐ h) ≫ₐ (rig ..).hom = (rig ..).hom ≫ₐ ((f ⊗ₐ h) ⊗ₐ g) := by
  apply (tAssoc A D B).hom_monic.cancel.mp
  simp [rig,IsoA.tensor, tAssoc_nat]
  rw [← Mor.seq_assoc,tAssoc_nat]
  simp [← tMap_seq, tBraid_nat]

def liftSail (s : Sb (X ⊗ₒ Y)) (Z : N) : Sb ((X ⊗ₒ Z) ⊗ₒ Y) :=
  (rig X Y Z).hom.push (s.tensor ⊤)

lemma sail_take (s : Sb (X ⊗ₒ Y)) (Z : N) :
    (tAssoc ..).hom.pull (sail s Z) = liftSail s Z := by
  rw [IsoA.pull_eq_push,sail,flipWing,wing,← Mor.seq_push,← Mor.seq_push]
  rfl

lemma covers_take [Measured N] [TensorMeasured N] (s : Sb (X ⊗ₒ Y)) (v : Check Z) :
    (tAssoc ..).hom.pull (covers s v) = s.boxPlus v.map.ker := by
  rw [covers, wing, ← Mor.seq_pull, ← tAssoc_nat, Mor.seq_pull,
    (IsoA.hom_monic _).pull_push,tMap_aid,Sb.tensor_top,pre_right,Mor.aid_pull]

end

variable {R : Arith}
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}

variable [Arith.NeutralTensor R]

lemma Arrow.rig (X Y Z : World R U) :
    Arrow (rig X Y Z).hom (fun i ↦ (rig (gen X i) (gen Y i) (gen Z i)).hom) :=
  (Arrow.tAssoc_hom X Y Z).seq <|
    ((Arrow.id X).tensor (Arrow.tBraid_hom Y Z)).seq (Arrow.tAssoc_inv X Z Y)

lemma Audit.liftSail {A B : I → R.G} (f : ∀ i, Mor (A i) (gen X i)) (g : ∀ i, Mor (B i) (gen Y i))
    {s S} (h : Audit (fun i ↦ f i ⊗ₐ g i) s S) (Z : World R U) :
    Audit (fun i ↦ (f i ▷ₐ gen Z i) ⊗ₐ g i)
      (fun i ↦ liftSail (s i) (gen Z i)) (liftSail S Z) :=
  (h.tensor (Audit.top Z)).slide _ (fun _ ↦ rig ..) _ (Arrow.rig _ _ _) (fun _ ↦ rig_nat ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
