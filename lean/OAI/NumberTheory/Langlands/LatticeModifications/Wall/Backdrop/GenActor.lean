module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Score.ScoreActor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop.BackdropBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Field
public import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField.PerfectBranch

/-!
# Transition from the main presentation to the satellite
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop

open AlgebraicGeometry.Langlands

open Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {D : CFF.FunctionField R.k} {T : Finset D.Places} (b : Backdrop S D T)

lemma exists_genActor (w) : ∃ a, b.generic.Transfer (b.satGen w) a :=
  Score.exists_transfer (b.compat w).symm

def genActor (w) := (b.exists_genActor w).choose

lemma genActor_spec (w) : b.generic.Transfer (b.satGen w) (b.genActor w) :=
  (b.exists_genActor w).choose_spec

lemma genActor_off {w} (hw : w ∉ T) : b.genActor w = 1 := by
  apply (b.genActor_spec w).unique
  rw [show b.satGen w = b.generic from b.off w hw]
  exact Transfer.one _

lemma genActor_dst (w) (i : S.Panel) :
    ((b.genActor w i.1).1 i.2).2 = b.adapter i w :=
  b.adapter_unique _ _ (eq_inv_mul_iff_mul_eq.mp ((b.genActor_spec w).dst i.1 i.2))

def atLocal {w : D.Places} (hw : w ∉ T) : D.reg T →+* D.localRing w :=
  (Subalgebra.inclusion (show D.reg T ≤ D.localRing w from fun _ hx => hx w hw)).toRingHom

lemma sat_off {w} (hw : w ∉ T) : b.sat w = b.main.map (atLocal hw) := by
  apply Score.map_injective (f := (D.localRing w).val.toRingHom) Subtype.val_injective
  rw [← Score.map_comp,b.off w hw]; rfl

variable (β : CFF.Branch F.K R.k D.F)

def evalSat := (b.sat β.w).map (D.evalLocal β).toRingHom

variable (hv : β.Valid T)

def evalMain := b.main.map (D.evalReg β hv).toRingHom

lemma evalMain_on (hp : 0 < β.paramNorm) :
    b.evalMain β hv = b.generic.map (D.evalField β hp).toRingHom := by
  rw [evalMain,generic,← Score.map_comp]
  congr 1
  exact RingHom.ext fun x => (D.evalReg_apply ..).trans (D.evalField_apply ..).symm

lemma evalSat_on (hp : 0 < β.paramNorm) :
    b.evalSat β = (b.satGen β.w).map (D.evalField β hp).toRingHom := by
  rw [evalSat,satGen,← Score.map_comp]
  congr 1
  exact RingHom.ext fun x => ((D.evalField_apply ..).trans (D.eval_of_mem β x.2)).symm

lemma evalSat_off (hw : β.w ∉ T) : b.evalSat β = b.evalMain β hv := by
  rw [evalMain,evalSat,b.sat_off hw,← Score.map_comp]
  congr 1
  exact RingHom.ext fun x => ((D.evalReg_apply ..).trans (D.eval_of_mem β (x.2 _ hw))).symm

lemma eval_transfer :
    ∃ a, (b.evalMain β hv).Transfer (b.evalSat β) a := by
  by_cases hw : β.w ∈ T
  · rw [b.evalMain_on β hv (hv hw),b.evalSat_on β (hv hw)]
    exact ⟨_,(b.genActor_spec β.w).map _⟩
  · rw [b.evalSat_off β hv hw]
    exact ⟨1,Transfer.one _⟩

def evalActor := (b.eval_transfer β hv).choose

lemma evalActor_spec : (b.evalMain β hv).Transfer (b.evalSat β) (b.evalActor β hv) :=
  (b.eval_transfer β hv).choose_spec

lemma evalActor_on (hp : 0 < β.paramNorm) :
    b.evalActor β hv =
      Changes.map (WittVector.map (D.evalField β hp).toRingHom) (b.genActor β.w) := by
  apply (b.evalActor_spec β hv).unique
  rw [b.evalMain_on β hv hp,b.evalSat_on β hp]
  exact (b.genActor_spec β.w).map _

lemma evalActor_off (hw : β.w ∉ T) : b.evalActor β hv = 1 := by
  apply (b.evalActor_spec β hv).unique
  rw [b.evalSat_off β hv hw]
  exact Transfer.one _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop
