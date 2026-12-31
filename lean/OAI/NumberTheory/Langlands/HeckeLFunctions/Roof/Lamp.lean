module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.LScalar

/-!
# Integral scalars

With wires over N, throughout use integral scalars via wires. Tensor
embeddings over wires then automatically preserve them.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve
open scoped Ac

variable {k : Type} [Field k] {C D : Ac.{0}}

section tools

variable {s : k → ∀ X : C, Mor X X} {t : k → ∀ X : D, Mor X X}
  [KAction s] [KAction t]
  (f : AF C D) (h : ∀ a X, f.map (s a X) = t a (f X))

def endK (h : ∀ a X, f.map (s a X) = t a (f X)) (X : C) :
    KEnd s X →ₐ[k] KEnd t (f X) where
  __ := f.endHom X
  commutes' a := h a X

theorem endK_apply (X) (x) :
    KEnd.hom (endK f h X x) = f.map (KEnd.hom x) := rfl

theorem endK_reflects [Abel C] [Abel D] (X) (hf : f.Faithful) :
    Function.Injective (endK f h X) ∧ ∀ x, IsUnit (endK f h X x) → IsUnit x :=
  ⟨fun _ _ e => KEnd.ext (hf (congrArg KEnd.hom e)), fun x hx =>
    (Mor.isUnit_iff (KEnd.hom x)).mpr
      (hf.of_map_isIso ((Mor.isUnit_iff _).mp hx))⟩

end tools

variable [Tensor C] [Tensor D] {N : Ac.{0}} [Tensor N]

variable (s : k →+* Mor (tUnit N) (tUnit N))

def lamp (F : TFun N C) (a : k) (X : C) : Mor X X :=
  tScalar (F.mapUnit (s a)) X

instance (F : TFun N C) : KAction (lamp s F) where
  one X := by
    rw [lamp, map_one, show (1 : Mor (tUnit N) (tUnit N)) = aid _ from rfl]
    simp
  mul a b X := by
    rw [lamp, map_mul]
    exact (congrArg (tScalar · X) (F.mapUnit_seq ..)).trans (tScalar_seq ..)
  add a b X := by simp [lamp]
  nat _ _ := tScalar_nat ..

instance (F : TFun N C) : KTensor (lamp s F) where
  left _ _ _ := (tScalar_tensor_left ..).symm

theorem lit {F : TFun N C} {G : TFun N D} {f : TFun C D} (i : TI (F.seq f) G)
    (a : k) (X : C) : f.map (lamp s F a X) = lamp s G a (f X) := by
  rw [lamp, lamp, f.map_tScalar, ← TFun.seq_mapUnit, TFun.mapUnit_congr i.toAI]

variable {R S : Arith}

def oil (F : TFun N R.B) : k →+* R.k :=
  R.kEnd.symm.toRingHom.comp ((F.seq R.objT).mapUnitHom.comp s)

theorem lit_gen (F : TFun N R.B) :
    R.genericScalar (oil s F) = lamp s (F.seq R.genT) := by
  funext a X
  rw [genericScalar, lamp]
  change tScalar (R.ηT.mapUnit ((F.seq R.objT).mapUnit _)) _ = _
  rw [TFun.seq_mapUnit, TFun.seq_mapUnit, ← TFun.seq_mapUnit,
    TFun.mapUnit_congr (F := R.objT.seq R.ηT) (G := R.genT) R.genericIso]

theorem lit_based {F : TFun N R.B} {G : TFun N S.B}
    (f : BasedTMap F G) (a : k) (X) :
    f.g.map (R.genericScalar (oil s F) a X) = S.genericScalar (oil s G) a (f.g X) := by
  rw [lit_gen, lit_gen]
  exact lit s f.gTI _ _

/-- Generic map on endomorphisms. -/
abbrev bring {F : TFun N R.B} {G : TFun N S.B} (f : BasedTMap F G) (A : R.Bundle) :
    R.End (oil s F) A.gen →ₐ[k] S.End (oil s G) (f.bundle A).gen :=
  endK f.g (lit_based s f) A.gen

theorem oil_based {F : TFun N R.B} {G : TFun N S.B} (f : BasedTMap F G) (x) :
    f.cT.mapUnit (R.kEnd (oil s F x)) = S.kEnd (oil s G x) :=
  (TFun.seq_mapUnit (F.seq R.objT) f.cT (s x)).symm.trans
    (TFun.mapUnit_congr (G := G.seq S.objT) f.cAI _)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
