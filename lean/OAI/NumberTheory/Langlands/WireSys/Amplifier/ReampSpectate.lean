module

public import OAI.NumberTheory.Langlands.Reamp

import OAI.NumberTheory.Langlands.WireSys.Preamp
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Spectator in an amplifier

The `turn` isomorphism exchanges the spectator and battery positions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac
universe u
variable {N : Ac.{u}} [Tensor N] (P : WireSys N) {X E A : N}

namespace Amplifier

private theorem slide (E A X : N) :
    (turn E A X).hom =
    (tAssoc ..).inv ≫ₐ (tBraid ..).hom ▷ₐ _ ≫ₐ (tAssoc ..).hom := rfl

private theorem slide_inv (E A X : N) :
    (turn E A X).inv =
    ((tAssoc ..).inv ≫ₐ (tBraid ..).inv ▷ₐ _) ≫ₐ (tAssoc ..).hom := rfl

private theorem turn_lcyl (h : P.mass E = 1) (u : P.pred (E ⊗ₒ X)) :
    P.map (turn E A X).hom ((P.spectate E h).ten.lcyl A u) = P.ten.lcyl A u := by
  change P.map _ (P.map (E ◁ₐ (tBraid X A).hom) (P.map _ (P.ten.cyl _ u))) = _
  rw [← P.toPP.map_seq, ← P.toPP.map_seq]
  rw [TensorPP.lcyl]
  congr 1
  rw [slide]
  strings

private theorem turn_base (h : P.mass A = 1) (u : P.pred (A ⊗ₒ X)) :
    P.map (turn E A X).hom (P.ten.lcyl E u) = (P.spectate A h).ten.lcyl E u := by
  rw [← turn_lcyl P h u, ← P.toPP.map_seq]
  have e : (turn A E X).hom ≫ₐ (turn E A X).hom = aid _ := by
    simp only [slide]
    strings
  rw [e, P.toPP.map_aid]

/-- Exchange two spectators. -/
private def exchange (e : P.mass E = 1) (a : P.mass A = 1) :
    ((P.spectate E e).spectate A (by simpa)).Emb
      ((P.spectate A a).spectate E (by simpa)) where
  app {X} := P.map (turn E A X).hom
  app_top := P.toPP.map_hom_top _
  app_bot := P.toPP.map_bot _
  app_inf := (P.toPP.iso _).map_inf
  app_sup := P.toPP.map_sup _
  app_map f u := by
    change P.map _ (P.map (_ ◁ₐ (_ ◁ₐ f)) _) = P.map (_ ◁ₐ (_ ◁ₐ f)) (P.map _ _)
    rw [← P.toPP.map_seq, ← P.toPP.map_seq]
    congr 1
    simp only [slide]
    strings
  app_pre f u := by
    change P.map _ (P.pre (_ ◁ₐ (_ ◁ₐ f)) _) = P.pre (_ ◁ₐ (_ ◁ₐ f)) (P.map _ _)
    rw [P.toPP.map_hom, P.toPP.map_hom, ← P.toPP.pre_seq, ← P.toPP.pre_seq]
    congr 1
    simp only [slide_inv]
    strings
  rk_app := P.rk_map_hom _
  app_cyl Y X u := by
    change P.map _ (P.map (_ ◁ₐ _) (P.map _ (P.ten.cyl Y _))) =
      P.map (_ ◁ₐ _) (P.map _ (P.ten.cyl _ (P.map _ _)))
    rw [TensorPP.cyl_map]
    simp only [← P.toPP.map_seq]
    congr 1
    simp only [slide]
    strings

variable {S : Store.{u}} {B : ChartBook S}

private theorem install_turn (K : PackOn B N) (h : P.mass E = 1)
    {i j k} (s : B.Split i j k)
    (u : P.pred (E ⊗ₒ K.bat j ⊗ₒ X)) :
    P.map (turn E _ X).hom (K.install (P.spectate E h) s u) =
    K.install P s (P.map (turn E _ X).hom u) := by
  rw [PackOn.install, PackOn.install, TensorPP.lcyl_map, ← turn_lcyl P h u]
  change P.map _ (P.map (_ ◁ₐ _) _) = _
  simp only [← P.toPP.map_seq]
  congr 1
  simp only [slide]
  dsimp only [PackOn.prepend, IsoA.trans, IsoA.symm, AF.iso, tRight]
  strings

private theorem relocate_turn (K : PackOn B N) (h : P.mass E = 1)
    {m i j} (s : B.Sends m i j)
    (u : P.pred (E ⊗ₒ K.bat i ⊗ₒ X)) :
    P.map (turn E _ X).hom (K.relocate (P.spectate E h) s u) =
    K.relocate P s (P.map (turn E _ X).hom u) := by
  rw [PackOn.relocate, PackOn.relocate]
  change P.map _ (P.map (_ ◁ₐ _) _) = _
  rw [← P.toPP.map_seq, ← P.toPP.map_seq]
  congr 1
  simp only [slide]
  strings

variable {P} {K : PackOn B N} {Q : WireSys N}

public theorem exists_spectate (L : P.Amplifier K Q) (h : P.mass E = 1) :
    ∃ D, L.IsSpectate h D := by
  refine ⟨{
    small := fun i => (P.mass_spectate E h _).trans (L.small i)
    base := L.base.underSpectator h
    hide i := ((L.hide i).underSpectator (by simpa)).comp (exchange P h (L.small i))
    hide_install {i j k} s X u := by
      change L.close k (P.map (turn E _ X).hom _) = L.close j _
      rw [install_turn, close_install]
      rfl
    hide_lcyl i X u := by
      change L.close i (P.map (turn E _ X).hom _) = L.base u
      rw [turn_lcyl, close_lcyl]
  }, fun _ => rfl, fun _ _ _ => rfl, ?_, fun d => ⟨?_, ?_⟩⟩
  · intro i X u
    change L.close i (P.map (turn E _ X).hom (P.ten.lcyl E u)) = _
    rw [turn_base P (L.small i)]
    exact (L.hide i).app_lcyl E u
  · intro X i u
    exact d.support i (P.map (turn E _ X).hom u)
  · intro m i j s X u
    change Storage.move _ _ (L.close i (P.map (turn E _ X).hom u)) =
      L.close j (P.map (turn E _ X).hom _)
    rw [relocate_turn]
    exact d.equiv _ _

end Amplifier
end OAI.NumberTheory.Langlands.WireSys
