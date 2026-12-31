module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rebase
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct

/-!
# Rational action on a meromorphic family
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}

namespace MerTune

variable (g : R.JAll) (x : C.MerTune Q)

variable (Q) in
def left (i : R.I) : Gauge R.n R.E Q.MF :=
  Gauge.map Q.incl.mf (Gauge.map MF.of (F.gauge (g i)))

lemma pole_left (i) : (left Q g i).Pole 0 :=
  (Gauge.pole_mf_of _).map _ Q.incl.mf_bound

variable (C Q) in
lemma fixed_left (i) : (C.merTags Q i).F (left Q g i) = left Q g i := by
  have a : (C.overTags F.osc i).F (F.gauge (g i)) = _ := F.gauge_fixed _
  have h := ((C.merTagsHom Q.incl i).comp (C.toMer F.osc i)).F (F.gauge (g i))
  rw [a] at h
  exact h.symm

def move : C.MerTune Q := fun i => (x i).transport _ (fixed_left C Q g i)

lemma rebases_move : x.Rebases (x.move g) := by
  constructor
  · intro i; exact ⟨_,rfl,pole_left g i⟩
  · rintro ⟨i,j⟩
    cases j with
    | inl j =>
      refine ⟨left Q g i,?_,pole_left g i⟩
      rw [tail,tail,← mul_assoc]
      congr 1
      exact Tags.Framed.transport_latFrame ..
    | inr j =>
      refine ⟨1,by rw [one_mul]; rfl,?_⟩
      exact Gauge.Pole.one

lemma move_map {Q' : Osc F} (f : Osc.Hom Q Q') :
    (x.move g).map f = (x.map f).move g := by
  have h := Q.incl.mf_comp f
  rw [f.comp_incl] at h
  refine ext rfl (funext fun i => ?_)
  change Gauge.map _ (left _ g i * _) = left _ g i * _
  rw [map_mul,left,left,h]
  rfl

end MerTune

namespace Path

open AlgebraicGeometry.Langlands

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
  (g : R.JAll) (x : C.Path A)

def move : C.Path A where
  tune := x.tune.move g
  strings z := g • x.strings z
  match_strings z i := by
    rw [MerTune.move_map,MerTune.move,Tags.Framed.transport_string,← x.match_strings]
    refine Tags.String.ext (funext fun j => ?_) rfl
    have e : MerTune.left F.osc g i = Gauge.map MF.of (F.gauge (g i)) := by
      rw [MerTune.left,Osc.Hom.incl_osc,Osc.Hom.mf_id]; rfl
    change Coset.map _ _ (C.toMer F.osc i).square (_ • _) = MerTune.left _ g i • _
    rw [e,Coset.map_smul]
    rfl

@[simp] lemma strings_move (z) : (x.move g).strings z = g • x.strings z := rfl

lemma harbor_move {b N} (h : x.Harbor b N) : (x.move g).Harbor b N :=
  (x.tune.rebases_move g).harbor h

@[simp] lemma voltage_move : (x.move g).voltage = x.voltage :=
  (x.tune.rebases_move g).voltage

end Path
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
