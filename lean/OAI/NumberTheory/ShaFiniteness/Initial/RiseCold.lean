module
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseRange
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Cold
public import OAI.NumberTheory.ShaFiniteness.Op.RankFull

/-!
# Cold action descent
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open OAI.NumberTheory.HeckeWeil.AR
variable (u : Play) {D : Stage} {P : RC.Cold u.z.C D} {s : Stamp}
  {X : D.Obj} (l : P.Link (u.z.X (lip s)) X)

def rise : BAction u.d X where
  act T := l.map l (u.playX (lip s) T)
  act_one := by rw [u.playX_one (u.lip_live s), l.map_id]; rfl
  act_add h k := by rw [u.playX_add (u.lip_live s) h k, l.map_add]
  act_mul h k := by rw [u.playX_mul (u.lip_live s) h k, l.map_comp l]; rfl

theorem rise_spec : SpecRank u.d.n (u.rise l).vert := by
  apply SpecAction.rank_of_full
    ⟨(u.rise l).vert_add,(u.rise l).vert_mul,(u.rise l).vert_one⟩
  intro A h p k
  have hs : Function.Surjective ((u.rise l).vert A) :=
    l.surjective l (u.playX_full (u.lip_live s) p h k).2
  rw [Stage.Obj.Hom.range_eq_top.mpr hs]
  simp

end OAI.NumberTheory.ShaFiniteness.Init.Play
