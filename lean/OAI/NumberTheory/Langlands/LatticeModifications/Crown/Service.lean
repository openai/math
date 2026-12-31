module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Klavier
public import OAI.NumberTheory.Langlands.LatticeModifications.Census

/-!
# Service of a reading over the cheaper rig
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crown

open Wall

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {B : Type} [Fintype B] [DecidableEq B]
    {g : Rise l B} {D : Diadem g} (k : Crown D) {X Y : D.Rig}

include k

lemma service {z : g.Tags} (fit : D.Fits z) (e : X.Arrow Y)
    (s : (g.scene g.base z).Strings) (d : D.A.D.Stone) :
    ∃ y : Y.Fingers,
      (∀ u, Y.M.read Y.r D.stamp.t s d u = D.A.depth * y.eval u) ∧
      ∃ f : (g.scene g.base z).Framed, f.strings = s ∧
        ∃ t, ∃ ht : X.M.Arrived X.r D.stamp.t f.pilot d t,
          ht.touch D.A.positive = e.drop y := by
  obtain ⟨f,rfl⟩ := Scene.strings_surjective s
  have cal := k.epoch.cal (D.stamp.active g g.base _ z fit) Y
  obtain ⟨v,hv⟩ := (cal.unique f.pilot d).exists
  have hv' := hv.mono e.map e.reads
  rw [e.unit, PNat.one_coe, pow_one] at hv'
  refine ⟨hv.touch cal.pos, fun u => ?_, f,rfl,_,hv',rfl⟩
  rw [cal.read_spec f hv]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Crown

