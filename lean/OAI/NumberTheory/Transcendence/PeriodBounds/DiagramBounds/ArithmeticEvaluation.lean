module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ArithmeticSeeds
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Eval

/-!
# ArithmeticPlans evaluation

Given legal actions at each transport gate, evaluate in Hall.
Expression operations via Rope's evaluation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticPlans

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Presentation VolumeComparison Filter
open scoped Alphabet unitInterval

variable [OperatorBounds] {ι : Type} (K : ArithmeticPlans ι) (C : PriceSystem ι)
  [Digit] {X Y : Type} [Alphabet X] [Alphabet Y] {p q : Pile} {P : SeedTable}

abbrev Action (X : Reg ι) := Mov (X.safe C.mood) (X.safe C.mood)

def warm (e : SeedExpr X) : Hall C ((K.row X).safe C.mood) :=
  (K.lay (Action C) e).eval C (fun _ => id)

lemma warm_tile (t : ℝ) :
    K.warm C (.tile X t) = C.ghz _ 0 (K.k * max t 0) := by
  rw [warm, lay, Seed.eval, tendsto_const_nhds.limUnder_eq, tendsto_const_nhds.limUnder_eq]

lemma warm_tensor (e : SeedExpr X) (f : SeedExpr Y) :
    K.warm C (.tensor e f) = run (AdmissibleGate.perm (rowZip K.l X Y))
      (K.warm C e ⊠ K.warm C f) := by
  rw [warm, lay, Seed.eval, Seed.eval]
  rfl

lemma warm_perm (e : X ≃ Y) (s : SeedExpr X) :
    K.warm C (.perm e s) = run (AdmissibleGate.perm (rowMap K.l e)) (K.warm C s) := by
  rw [warm, lay, Seed.eval]
  rfl

variable (g : K.GateEvaluation P (Action C))

def dine (a : SeedTree P X p) : Hall C ((K.table X p).safe C.mood) :=
  (K.render g a).eval C (fun _ => id)

lemma eval_render {G : Reg ι → Type*} (s : Program C.mood G) (g : K.GateEvaluation P G) (a : SeedTree P X p) :
    (K.render g a).eval C s = K.dine C (fun j => s _ (g j)) a := by
  rw [dine, ← K.map_render g s, Seed.eval_map]
  rfl

lemma dine_known (e : SeedExpr X) :
    K.dine C g (.known p e) = K.warm C e ⊠ hallO C ((K.modes p).safe C.mood) := by
  rw [dine, SeedTree.known, render, clippedMesh, Seed.eval, Seed.eval]
  rfl

lemma dine_blend (t : I) (a b : SeedTree P X p) :
    K.dine C g (.blend t a b) = chord (K.dine C g a) (K.dine C g b) t := by
  rw [dine, SeedTree.blend, render, Seed.eval]
  rw [tendsto_const_nhds.limUnder_eq]
  rfl

lemma dine_shot (j : P.Tag) (e : SeedExpr (P.E j)) :
    K.dine C g (.shot j e) = run (AdmissibleGate.perm (K.serve P j))
      ((g j).act C ((hallO C ((K.row (P.M j)).safe C.mood) ⊠ K.warm C e)
        ⊠ hallO C (K.M.safe C.mood))) := by
  rw [dine, SeedTree.shot, render, clippedMesh, Seed.eval, Seed.eval, Script.eval, Seed.eval,
    Seed.eval, Seed.eval, Seed.eval]
  rfl

open VolumeComparison.Rope

private lemma dine_read (a : SeedTree P X p) :
    K.dine C g a = a.read (pure ()) (fun b => (K.clippedMesh g b).eval C (fun _ => id)) := by
  induction a with
  | leaf b => rw [dine, render, Rope.read]
  | seg t a b ha hb =>
    have ht : t = (fun _ => t ()) := by funext x; cases x; rfl
    rw [ht]
    change K.dine C g (.blend _ _ _) = _
    rw [dine_blend, Rope.read, tendsto_const_nhds.limUnder_eq, ha, hb]

lemma dine_perm (e : X ≃ Y) (a : SeedTree P X p) :
    K.dine C g (.perm e a) = run (AdmissibleGate.perm (K.send p e)) (K.dine C g a) := by
  rw [dine_read, dine_read, SeedTree.perm, read_map]
  apply read_eq
  · exact fun _ _ _ => run_chord ..
  · exact All.of_true fun i => by rw [clippedMesh, Seed.eval]

lemma dine_tensor (a : SeedTree P X p) (b : SeedTree P Y q) :
    K.dine C g (.tensor a b) = run (AdmissibleGate.perm (K.join X Y p q))
      (K.dine C g a ⊠ K.dine C g b) := by
  rw [dine_read, dine_read, dine_read, SeedTree.tensor]
  apply read_bi (m := fun a b => run _ (a ⊠ b))
  · intro y a b t
    rw [← run_chord]
    exact congrArg _ ((isometry_pack_right y).map_chord a b t)
  · intro y a b t
    rw [← run_chord]
    exact congrArg _ ((isometry_pack_left y).map_chord a b t)
  · exact All.of_true fun i => All.of_true fun j => by rw [clippedMesh, Seed.eval, Seed.eval]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticPlans
