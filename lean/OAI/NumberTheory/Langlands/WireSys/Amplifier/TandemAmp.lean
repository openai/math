module

public import OAI.NumberTheory.Langlands.PackOn.TandemPack
public import OAI.NumberTheory.Langlands.Amplifier
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Two amplifications in tandem

Successive full amplifications induce a single full amplification
on the tandem of the two stores. By the single-store results, this
also lets us build controllers after two amplifications.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Amplifier

open scoped Ac
open PackOn TensorPP
variable {S T : Store} {B : ChartBook S} {D : ChartBook T} {C : Ac} [Tensor C]
    {K : PackOn B C} {L : PackOn D C}
    {P Q R : WireSys C}
    (A : P.Amplifier K Q) (H : Q.Amplifier L R)
    {X Y : C}

private def half (i) (U : C) (h : Q.mass U = 1) (k : P.mass (K.bat i ⊗ₒ U) = 1) :
    (P.spectate _ k).Emb (Q.spectate _ h) where
  app p := A.close i (P.map (tAssoc _ U _).hom p)
  app_top {X} := by
    change A.close i (P.map (tAssoc (K.bat i) U X).hom ⊤) = ⊤
    rw [P.toPP.map_hom_top, close_top]
  app_bot {X} := by
    change A.close i (P.map (tAssoc (K.bat i) U X).hom ⊥) = ⊥
    rw [P.toPP.map_bot, close_bot]

  app_inf {X} p q :=
    (congrArg _ ((P.toPP.iso (tAssoc ..)).map_inf p q)).trans (A.close_inf ..)
  app_sup {X} p q :=
    (congrArg _ ((P.toPP.iso (tAssoc ..)).map_sup p q)).trans (A.close_sup ..)
  app_map {X Y} f p := by
    change A.close i (P.map (tAssoc ..).hom (P.map (_ ◁ₐ f) p)) = Q.map (U ◁ₐ f) _
    rw [← close_map, ← P.toPP.map_seq, ← P.toPP.map_seq, ← tAssoc_nat, tMap_aid]
  app_pre {X Y} f p := by
    change A.close i (P.map (tAssoc ..).hom (P.pre (_ ◁ₐ f) p)) = Q.pre (U ◁ₐ f) _
    rw [← close_pre]
    congr 1
    apply (P.toPP.iso (tAssoc _ U X).symm).injective
    change P.map (tAssoc ..).inv _ = P.map (tAssoc ..).inv _
    rw [P.toPP.map_inv_hom, P.toPP.map_inv, ← P.toPP.pre_seq,
      ← tAssoc_nat, tMap_aid, P.toPP.pre_seq, ← P.toPP.map_inv, P.toPP.map_inv_hom]
  rk_app p := (A.rk_close ..).trans (P.rk_map_hom _ p)
  app_cyl Y X p := by
    change A.close i (P.map (tAssoc ..).hom (P.ten.cyl12 Y p)) = Q.ten.cyl12 Y _
    rw [cyl12, cyl12, ← A.close_cyl12, ← close_map, cyl12, P.ten.cyl_map]
    simp only [← P.toPP.map_seq]
    rw [Mor.seq_assoc, ← tPentagon]
    rfl


open ChartBook

set_option backward.isDefEq.respectTransparency.types false in
private theorem pair_install {i j k : (B.tandem D).Chart} (h : (B.tandem D).Split i j k)
    (p : P.pred ((K.bat j.1 ⊗ₒ L.bat j.2) ⊗ₒ X)) :
    A.close k.1 (P.map (tAssoc ..).hom ((K.tandem L).install P h p)) =
    L.install Q (tandem_split.mp h).2 (A.close j.1 (P.map (tAssoc ..).hom p)) := by
  rw [← A.close_install (tandem_split.mp h).1, install, install, install]
  rw [lcyl, lcyl, lcyl]
  rw [← A.close_cyl12, cyl12, ← A.close_map, ← A.close_map]
  change A.close k.1 (P.map (tAssoc (K.bat _) (L.bat _) X).hom
    (P.map _ (P.map _ (P.ten.cyl (K.bat i.1 ⊗ₒ L.bat i.2) p)))) = _
  rw [← P.ten.cyl_assoc]
  simp only [P.ten.cyl_map, ← P.toPP.map_seq]
  congr 2
  dsimp only [prepend, PackOn.tandem, AF.iso, tRight, loft]
  strings


private theorem pair_lcyl (i : B.Chart) (U : C) (p : P.pred X) :
    A.close i (P.map (tAssoc ..).hom (P.ten.lcyl (K.bat i ⊗ₒ U) p)) =
      Q.ten.lcyl U (A.base p) := by
  rw [← A.close_lcyl i, lcyl, lcyl, lcyl, ← A.close_cyl12, cyl12, ← A.close_map,
    ← P.ten.cyl_assoc]
  simp only [P.ten.cyl_map, ← P.toPP.map_seq]
  congr 2
  strings

include H in
include A in
private theorem sm : (K.tandem L).Small P.mass := by
  intro i
  change P.mass (K.bat i.1 ⊗ₒ L.bat i.2) = _
  rw [P.mass_tensor, A.small, A.base.mass_eq, H.small, one_mul]

public def tandem : P.Amplifier (K.tandem L) R where
  small := sm A H
  base := H.base.comp A.base
  hide i := (H.hide i.2).comp (half A i.1 _ (H.small _) (sm A H i))
  hide_install {i j k} h X p := by
    change H.close k.2 (A.close k.1 (P.map (tAssoc ..).hom ((K.tandem L).install P h p))) = _
    erw [pair_install, H.close_install]
    rfl
  hide_lcyl i X p := by
    change H.close i.2 (A.close i.1 (P.map (tAssoc ..).hom (P.ten.lcyl (_ ⊗ₒ _) p))) = _
    rw [pair_lcyl, H.close_lcyl]
    rfl


public theorem tandem_close (i : (B.tandem D).Chart)
    (p : P.pred ((K.bat i.1 ⊗ₒ L.bat i.2) ⊗ₒ X)) :
    (A.tandem H).close i p = H.close i.2 (A.close i.1 (P.map (tAssoc ..).hom p)) := by rfl

public theorem close_close (i : B.Chart) (j : D.Chart) (p : P.pred (K.bat i ⊗ₒ L.bat j ⊗ₒ X)) :
    H.close j (A.close i p) = (A.tandem H).close (i,j) (P.map (tAssoc ..).inv p) := by
  erw [tandem_close]
  exact congrArg (fun z => H.close j (A.close i z))
    (P.toPP.map_hom_inv (tAssoc (K.bat i) (L.bat j) X) p).symm

variable {A H}

public theorem Full.tandem (a : A.Full) (b : H.Full) : (A.tandem H).Full := by
  intro X p
  obtain ⟨j,q,rfl⟩ := b p
  obtain ⟨i,v,rfl⟩ := a q
  exact ⟨_,_, (close_close A H i j v).symm⟩

end OAI.NumberTheory.Langlands.WireSys.Amplifier
