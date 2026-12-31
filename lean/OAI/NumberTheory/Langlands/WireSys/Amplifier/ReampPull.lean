module

public import OAI.NumberTheory.Langlands.Reamp

import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Pulling amplification to a new set of wires
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Amplifier

open scoped Ac
universe u

variable {N M : Ac.{u}} [Tensor N] [Tensor M]
variable {S T : Store.{u}} {B : ChartBook S} {C : ChartBook T}
variable {K : PackOn B N} {L : PackOn C M}
variable {ρ : S.Hom T} {p : B.Morphism C ρ} {F : TFun N M}
variable (c : K.Transport L p F) {i j k : B.Chart} {X Y : N}

section

private theorem adap (i) (X) : (adapter c i X).hom =
    (c.bat i).hom ▷ₐ _ ≫ₐ (F.mul ..).hom := rfl

private theorem naturality (i) (f : Mor X Y) :
    _ ◁ₐ F.map f ≫ₐ (adapter c i Y).hom =
    (adapter c i X).hom ≫ₐ F.map (_ ◁ₐ f) := by
  rw [adap, raₐ% wl_seq_wr, adap, Mor.seq_assoc, ← F.mul_nat_left, raₐ% wr_seq_wl]

private theorem renamed {m} (h : B.Sends m i j) (X) :
    (L.ren (p.sends h)).hom ▷ₐ _ ≫ₐ (adapter c j X).hom =
    (adapter c i X).hom ≫ₐ F.map ((K.ren h).hom ▷ₐ _) := by
  rw [adap, ← raₐ% wr_seq, c.ren, wr_seq, Mor.seq_assoc, F.mul_nat_right, adap, Mor.seq_assoc]

private theorem triple (i) (X Y) :
    (adapter c i X).hom ▷ₐ F Y ≫ₐ (F.mul ..).hom ≫ₐ F.map (tAssoc ..).hom =
    (tAssoc ..).hom ≫ₐ _ ◁ₐ (F.mul X Y).hom ≫ₐ (adapter c i (X ⊗ₒ Y)).hom := by
  rw [adap, wr_seq, Mor.seq_assoc, F.assoc, raₐ% tAssoc_nat,
    tMap_aid, raₐ% wr_seq_wl, adap, raₐ% wl_seq_wr]

private theorem packed (h : B.Split i j k) (X) :
    (L.prepend (p.split h) (F X)).hom ≫ₐ (adapter c k X).hom =
    _ ◁ₐ (adapter c j X).hom ≫ₐ (adapter c i (K.bat j ⊗ₒ X)).hom ≫ₐ
      F.map (K.prepend h X).hom := by
  unfold PackOn.prepend
  simp only [IsoA.trans, IsoA.symm, AF.iso, tRight, AF.map_seq, Mor.seq_assoc]
  apply (tAssoc (L.bat (p i)) (L.bat (p j)) (F X)).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq, adap, ← raₐ% wr_seq, c.join h]
  simp only [adap, wr_seq, wl_seq, Mor.seq_assoc]
  rw [F.mul_nat_right]
  rw [raₐ% wl_seq_wr, ← raₐ% wr_seq_wl (c.bat i).hom (F.mul ..).hom,
    raₐ% wl_seq_wr, ← raₐ% tAssoc_nat, ← raₐ% F.assoc, ← raₐ% F.map_seq,
    IsoA.hom_inv, AF.map_aid, Mor.aid_seq]

end

section

variable (P : WireSys M)

private def code (i) (X) :
    P.pred (L.bat (p i) ⊗ₒ F X) ≃o (P.pull F).pred (K.bat i ⊗ₒ X) :=
  P.toPP.iso (adapter c i X)

private theorem install_code (h : B.Split i j k) (u : P.pred (L.bat (p j) ⊗ₒ F X)) :
    K.install (P.pull F) h (code c P j X u) =
    code c P k X (L.install P (p.split h) u) := by
  unfold PackOn.install code
  rw [pull_lcyl, PP.iso_apply, PP.iso_apply]
  change P.map (F.map (K.prepend h X).hom) _ = _
  rw [← P.toPP.map_seq _ (adapter c k X).hom, packed,
    P.toPP.map_seq, P.toPP.map_seq, ← P.ten.lcyl_map]
  rw [adap c i, P.toPP.map_seq, P.ten.lcyl_iso]

private theorem relocate_code {m} (h : B.Sends m i j) (u : P.pred (L.bat (p i) ⊗ₒ F X)) :
    K.relocate (P.pull F) h (code c P i X u) =
    code c P j X (L.relocate P (p.sends h) u) := by
  change P.map (F.map _) (P.map (adapter _ _ _).hom _) =
    P.map (adapter _ _ _).hom (P.map _ _)
  rw [← P.toPP.map_seq, ← P.toPP.map_seq, renamed]

private theorem lcyl_code (i) (u : P.pred (F X)) :
    (P.pull F).ten.lcyl (K.bat i) u =
      code c P i X (P.ten.lcyl (L.bat (p i)) u) := by
  rw [pull_lcyl, code, PP.iso_apply, adap, P.toPP.map_seq, P.ten.lcyl_iso]

private theorem cyl_code (i) (u : P.pred (L.bat (p i) ⊗ₒ F X)) (Y : N) :
    (P.pull F).ten.cyl12 Y (code c P i X u) =
    code c P i (X ⊗ₒ Y)
      (P.map (_ ◁ₐ (F.mul X Y).hom) (P.ten.cyl12 (F Y) u)) := by
  simp only [TensorPP.cyl12, pull_cyl, code, PP.iso_apply, TensorPP.cyl_map]
  change P.map (F.map _) _ = _
  simp only [← P.toPP.map_seq, Mor.seq_assoc, triple]

include c in
private theorem smallpull (hs : L.Small P.mass) : K.Small (P.pull F).mass :=
  fun i => (P.mass_iso (c.bat i)).symm.trans (hs _)

private def decode (hs : L.Small P.mass) (i) :
    ((P.pull F).spectate (K.bat i) (smallpull c P hs i)).Emb
      ((P.spectate (L.bat (p i)) (hs _)).pull F) where
  app {X} := (code c P i X).symm
  app_top := map_top _
  app_bot := map_bot _
  app_inf := map_inf _
  app_sup := map_sup _
  app_map {X Y} f u := by
    obtain ⟨u,rfl⟩ := (code c P i X).surjective u
    rw [OrderIso.symm_apply_apply]
    apply (code c P i Y).injective
    rw [OrderIso.apply_symm_apply]
    change P.map (F.map _) (P.map (adapter _ _ _).hom _) =
      P.map (adapter _ _ _).hom (P.map _ _)
    rw [← P.toPP.map_seq, ← P.toPP.map_seq]
    dsimp only [tLeft]
    rw [naturality]
  app_pre {X Y} f u := by
    change P.map (adapter c i X).inv (P.pre (F.map _) u) =
      P.pre _ (P.map (adapter c i Y).inv u)
    rw [P.toPP.map_inv, P.toPP.map_inv, ← P.toPP.pre_seq, ← P.toPP.pre_seq]
    dsimp only [tLeft]
    rw [naturality]
  rk_app {_} u := P.rk_map_hom (adapter _ _ _).symm u
  app_cyl Y X u := by
    obtain ⟨u,rfl⟩ := (code c P i X).surjective u
    rw [OrderIso.symm_apply_apply]
    apply (code c P i (X ⊗ₒ Y)).injective
    rw [OrderIso.apply_symm_apply]
    exact cyl_code c P i u Y

end

variable {P Q : WireSys M}

public theorem exists_pull (A : P.Amplifier L Q) : ∃ D, A.IsPull c D := by
  let lift (i) (X) (u) := A.close (p i) ((code c P i X).symm u)
  have eq i X u : lift i X (code c P i X u) = A.close (p i) u := by
    dsimp only [lift]
    rw [OrderIso.symm_apply_apply]
  refine ⟨{
    small := smallpull c P A.small
    base := A.base.pull F
    hide i := ((A.hide (p i)).pull F).comp (decode c P A.small i)
    hide_install {i j k} h X u := by
      change lift k X _ = lift j X u
      obtain ⟨u,rfl⟩ := (code c P j X).surjective u
      rw [install_code, eq, eq, close_install]
    hide_lcyl i X u := by
      change lift i X _ = A.base u
      rw [lcyl_code c, eq, close_lcyl]
  }, fun _ => rfl, fun _ _ _ => rfl, fun {V σ _} d => ⟨?_, ?_⟩⟩
  · intro X i u
    change Storage.Supports _ (σ.region (ρ.region (B.loc i))) (lift i X u)
    rw [← p.loc]
    exact d.support _ _
  · intro m i j hm X u
    change Storage.move _ _ (lift i X u) = lift j X _
    obtain ⟨u,rfl⟩ := (code c P i X).surjective u
    rw [relocate_code, eq, eq]
    exact d.equiv _ _

end OAI.NumberTheory.Langlands.WireSys.Amplifier
