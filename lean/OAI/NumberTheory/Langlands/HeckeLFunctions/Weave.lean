module

public import OAI.NumberTheory.Langlands.Commute
import OAI.NumberTheory.Langlands.Ctx.Structural
import OAI.NumberTheory.Langlands.TensorCoherence

/-!
# Two loaded wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open scoped Ac
variable {C : Ac} [Tensor C]

/-- Bundle two wires X,Y each with a battery; load H then K. -/
def weave (H K X Y : C) :
    IsoA ((H ⊗ₒ X) ⊗ₒ K ⊗ₒ Y) (K ⊗ₒ H ⊗ₒ X ⊗ₒ Y) :=
  (tSlide (H ⊗ₒ X) K Y).trans ((tLeft K).iso (tAssoc H X Y))

/-- Switch the two batteries, and switch the two wires. -/
def turn (H K X Y : C) :
    IsoA (K ⊗ₒ H ⊗ₒ X ⊗ₒ Y) (H ⊗ₒ K ⊗ₒ Y ⊗ₒ X) :=
  (tSlide K H _).trans ((tLeft H).iso ((tLeft K).iso (tBraid X Y)))

private lemma eqHom {A B : Ctx C.core} {e f : A.Iso B}
    {a b : GA A.gobj B.gobj}
    (h : Ctx.Structural e a) (k : Ctx.Structural f b)
    (p : e = f) : IsoA.hom (C := C) a = IsoA.hom b := by
  subst f; rw [h.unique k]

lemma weave_turn (H K X Y : C) :
    (weave H K X Y).hom ≫ₐ (turn H K X Y).hom =
      (tBraid (H ⊗ₒ X) (K ⊗ₒ Y)).hom ≫ₐ (weave K H Y X).hom := by
  let leaf (x : C) : Ctx C.core := ⟨.leaf, fun _ => x⟩
  let h := leaf H; let k := leaf K
  let x := leaf X; let y := leaf Y
  have slide (a b c : Ctx C.core) := (Ctx.Structural.assoc a b c).symm.trans
    (((Ctx.Structural.braid a b).pair (.refl c)).trans (.assoc ..))
  have w (a b c d : Ctx C.core) := (slide (a.pair c) b d).trans
    ((Ctx.Structural.refl b).pair (.assoc a c d))
  have t := (slide k h (x.pair y)).trans
    ((Ctx.Structural.refl h).pair ((Ctx.Structural.refl k).pair (.braid x y)))
  refine eqHom ((w h k x y).trans t) ((Ctx.Structural.braid ..).trans (w k h y x)) ?_
  refine Ctx.Iso.ext fun i => ?_
  rcases i with (_|_)|(_|_) <;> rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions
