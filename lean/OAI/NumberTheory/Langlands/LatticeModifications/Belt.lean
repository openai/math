module

public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.Spectator
public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.SocketPower
public import OAI.NumberTheory.Langlands.LatticeModifications.Raw
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.Streams
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! EP left spectators. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

theorem Car.act_side {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
    {R : Graded N G} {F : AF N C} {A : Active F}
    {X Y : N} {g h k : G} (a : Car R A g X Y) (Z : N) (e : h + g = k) :
    A.wl Z (a.act e) ≫ₐ F.map (tAssoc ..).inv =
      F.map (tAssoc ..).inv ≫ₐ (a.whiskL Z).act e := by
  simp only [whiskL, arr_mk, act, Graded.join]
  streams A [(tBraid ..).hom] <;> strings


namespace Socket

open CategoryTheory.Langlands

variable {B : Bench} (s : Socket B) (Z : B.N)

/-- Left spectator action, written on rooms with fixed-right coefficient wire. -/
structure Belt where
  F : AF s.H.C s.H.C
  scales : F.Scales (B.rank Z)
  row (X D) : IsoA (F (s.eye.eval (X ⊗ₒ D))) (s.eye.eval ((Z ⊗ₒ X) ⊗ₒ D))
  cut (X D) (p : Sb (s.eye.eval D)) :
    (row X D).hom.push (F.sub (s.lcyl X p)) = s.lcyl (Z ⊗ₒ X) p
  side {G : Type} [AddCommGroup G] {R : Graded B.N G} {X Y g h k}
    (a : Car R s.eye.active g X Y) (e : h + g = k) :
    (row X (R.v h)).inv ≫ₐ F.map (a.act e) ≫ₐ (row Y (R.v k)).hom =
      (a.whiskL Z).act e

variable {s}

private def link (p : s.eye.Power) (X : B.N) :
    IsoA ((p.T.right Z) (s.eye.eval X)) (s.eye.eval (Z ⊗ₒ X)) :=
  (p.move X Z).trans (s.eye.eval.iso (tBraid ..))

private def row (p : s.eye.Power) (X D : B.N) :
    IsoA ((p.T.right Z) (s.eye.eval (X ⊗ₒ D))) (s.eye.eval ((Z ⊗ₒ X) ⊗ₒ D)) :=
  (link Z p _).trans (s.eye.eval.iso (tAssoc ..).symm)


private lemma slide (p : s.eye.Power) {X Y : B.N} (u : Mor (s.eye.eval X) (s.eye.eval Y)) :
    (p.T.right Z).map u ≫ₐ (link Z p Y).hom =
      (link Z p X).hom ≫ₐ s.eye.active.wl Z u := by
  simp only [link, IsoA.trans_hom, AF.iso_hom, Bench.Eye.Power.move]
  rw [← Mor.seq_assoc, p.wr, Mor.seq_assoc, Active.wr_braid, Mor.seq_assoc]

theorem lcyl_lcyl (s : Socket B) (X : B.N) {Y : B.N} (p : Sb (s.eye.eval Y)) :
    s.lcyl Z (s.lcyl X p) =
      (s.eye.eval.map (tAssoc ..).hom).push (s.lcyl (Z ⊗ₒ X) p) :=
  (s.port.ten.assoc_lcyl Z X p).symm

variable (s)

theorem has_belt [ActionRealization.{0}] (h : s.Backlit) : Nonempty (s.Belt Z) := by
  obtain ⟨w,-,p⟩ := s.exists_power h
  refine ⟨⟨_,w.scales Z,row Z w, ?_, ?_⟩⟩
  · intro X D b
    have key {Y} (c : Sb (s.eye.eval Y)) :
        (link Z w Y).hom.push ((w.T.right Z).sub c) = s.lcyl Z c := by
      rw [link, IsoA.trans_hom, AF.iso_hom, Mor.seq_push, lcyl_eq]
      exact congrArg _ (p Z c)
    rw [row, IsoA.trans_hom, Mor.seq_push, key, lcyl_lcyl, AF.iso_hom,
      ← Mor.seq_push, ← AF.map_seq]
    simp
  · intro G _ R X Y g h' k a e
    suffices hh : (w.T.right Z).map (a.act e) ≫ₐ (row Z w _ _).hom =
        (row Z w _ _).hom ≫ₐ (a.whiskL Z).act e by rw [hh]; simp
    simp only [row, IsoA.trans_hom, AF.iso_hom, IsoA.symm_hom]
    rw [← Mor.seq_assoc, slide, Mor.seq_assoc, Car.act_side, Mor.seq_assoc]

end Socket
end OAI.NumberTheory.Langlands.LatticeModifications
