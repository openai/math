module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Road
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Flare

/-! # Visibility along the road -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open PIT Filter Bench Eye Cache.Freight

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}
variable {a b c : Grain M.N} {p q : Batch M.N}

lemma Glint.refl (f : Shoot M a b) : Glint U v f f :=
  Eventually.of_forall fun _ => rfl

lemma Glint.seq {f g : Shoot M a b} {k l : Shoot M b c}
    (h : Glint U v f g) (d : Glint U v k l) :
    Glint U v (f.seq k) (g.seq l) :=
  (h.and d).mono fun _ e => seq_glimmer e.1 e.2

lemma Glint.to_haul {f g : Shoot M a b} (h : Glint U v f g) (p) :
    Glint U v (haul p f) (haul p g) := by
  filter_upwards [h] with i hi
  let k : Ent (M.R i) (v.lamp i).eye.active _ _ := Car.mk ((v.lamp i).eye.map (g.val i).arr)
  have j : (v.lamp i).eye.Carries (f.val i) k := hi
  have l : (v.lamp i).eye.Carries (g.val i) k := rfl
  exact Eq.trans (j.whiskR _) (Eq.symm (l.whiskR _))

private lemma sheen_fire {i H} {e : (M.bench i).Eye H} {x y}
    {f g : Mat (M.R i) _ x y} (h : e.Sheen f g) :
    e.map (M.fire i f) = e.map (M.fire i g) := by
  simp_rw [Machine.fire, sumMap, Eye.map_seq, h.eval]

private lemma glimmer {i H} {e : (M.bench i).Eye H} {x y : Atom (M.N i) Grade}
    (d : x.g = y.g) {m n : (M.bench i).Arr x.aux y.aux} (h : e.map m = e.map n) :
    e.map (Ent.ofEq (M.R i) (M.bench i).A d m).arr = e.map (Ent.ofEq (M.R i) (M.bench i).A d n).arr :=
  Eq.trans (Carries.ofEq _ d h) (Eq.symm (Carries.ofEq _ d rfl))

lemma Flare.glint {f g : MX M p q} (h : Flare U v f g) (m) (a) :
    Glint U v (toll (f.tape m) a) (toll (g.tape m) a) := by
  filter_upwards [h] with i hi
  unfold Shoot.val toll Shoot.fromWire
  apply glimmer
  beta_reduce
  erw [Eye.map_wl, Eye.map_wl]
  exact congrArg _ (sheen_fire (hi _))

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
