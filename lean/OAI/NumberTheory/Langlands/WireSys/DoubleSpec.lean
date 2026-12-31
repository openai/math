module

public import OAI.NumberTheory.Langlands.WireSys.Fore
public import OAI.NumberTheory.Langlands.WireSys.Spectate
public import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl

/-!
# Two spectators

Embed both the H-spectated and the K-spectated system in the
KH-spectated system. Prove independence across them.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] {K H X Y Z : C}

section

variable {P : PP C} (T : TensorPP P.toRawPP)

private theorem rect_cast (x : P.pred (H ⊗ₒ X)) (y : P.pred Y) :
    (T.spectate H).rect x (T.lcyl H y) =
      P.map (tAssoc H X Y).hom (T.rect x y) := by
  rw [TensorPP.rect, TensorPP.rect, P.map_hom_inf, T.assoc_lcyl]
  exact congrArg (fun q => _ ⊓ q) ((T.compat_spectate H).lcyl X y).symm

end

variable (W : WireSys C)

def rkCyl12 (Z : C) :
    RankHom (W.pred (H ⊗ₒ X)) (W.pred (H ⊗ₒ X ⊗ₒ Z)) :=
  (W.rankIso (tAssoc ..)).comp (W.rankCyl Z)

def rkCyl13 (Z : C) :
    RankHom (W.pred (H ⊗ₒ X)) (W.pred (H ⊗ₒ Z ⊗ₒ X)) :=
  (W.rankIso ((IsoA.refl H).tensor (tBraid X Z))).comp (W.rkCyl12 Z)

/-- Enlarge a spectator K to KH by adjoining H. -/
def aft (H : C) :
    RankHom (W.pred (K ⊗ₒ X)) (W.pred ((K ⊗ₒ H) ⊗ₒ X)) :=
  (W.rankIso (tAssoc K H X).symm).comp (W.rkCyl13 H)

theorem aft_apply (x : W.pred (K ⊗ₒ X)) (H : C) :
    W.aft H x = W.map (tAssoc K H X).inv (W.ten.cyl13 H x) := rfl

@[simp] theorem aft_scale :
    (W.aft H (K := K) (X := X)).scale = W.mass H := by simp [aft, rkCyl13, rkCyl12]

private theorem assoc_move (K H : C) (f : Mor X Y) :
    ((K ⊗ₒ H) ◁ₐ f) ≫ₐ (tAssoc ..).hom = (tAssoc ..).hom ≫ₐ K ◁ₐ (H ◁ₐ f) := by
  simpa only [tMap_aid] using (tAssoc_nat (aid K) (aid H) f)

def collapseSpectators (K H : C) :
    ((W.toPP.pull (tLeft K)).pull (tLeft H)).Hom
      (W.toPP.pull (tLeft (K ⊗ₒ H))).toRawPP where
  app {X} := W.map (tAssoc K H X).inv
  app_top {X} := by exact W.map_hom_top (tAssoc K H X).symm
  app_bot := by exact W.map_bot _
  app_sup _ _ := by exact W.map_sup ..
  app_inf {X} := by exact W.map_hom_inf (tAssoc K H X).symm
  app_map {X Y} f x := by
    change W.map (tAssoc ..).inv (W.map (K ◁ₐ (H ◁ₐ f)) x) =
      W.map ((K ⊗ₒ H) ◁ₐ f) _
    apply (W.iso (tAssoc K H Y)).injective
    rw [PP.iso_apply, PP.iso_apply, W.map_hom_inv, ← W.map_seq, assoc_move,
      W.map_seq, W.map_hom_inv]
  app_pre {X Y} f y := by
    change W.map (tAssoc ..).inv (W.pre (K ◁ₐ (H ◁ₐ f)) y) =
      W.pre ((K ⊗ₒ H) ◁ₐ f) _
    rw [W.map_inv, W.map_inv, ← W.pre_seq, ← W.pre_seq, assoc_move]

theorem collapse_compat (K H : C) :
    ((W.ten.spectate K).spectate H).Compat (W.ten.spectate (K ⊗ₒ H))
      (W.collapseSpectators K H) := by
  intro Y X x
  change W.map (tAssoc ..).inv (W.map (K ◁ₐ (tAssoc ..).hom) (W.ten.cyl12 Y x)) =
    W.ten.cyl12 Y (W.map (tAssoc ..).inv x)
  apply (W.iso (tAssoc K H _)).injective
  rw [PP.iso_apply, PP.iso_apply, W.map_hom_inv]
  simp only [TensorPP.cyl12, ← W.map_seq]
  symm
  rw [← tPentagon, W.map_seq, ← W.ten.cyl_map, W.map_hom_inv]

def foreHom (K H : C) :=
  (W.collapseSpectators K H).comp ((W.ten.lcylMate K).pull (tLeft H))

def aftHom (K H : C) :=
  (W.collapseSpectators K H).comp ((W.ten.spectate K).lcylMate H)

theorem aft_cyl12 (x : W.pred (K ⊗ₒ X)) (H Y : C) :
    W.aft H (W.ten.cyl12 Y x) = W.ten.cyl12 Y (W.aft H x) := by
  have e := (W.ten.spectate K).compat_spectate (P := W.toPP.pull (tLeft K)) H Y (X := X) x
  exact (congrArg (fun z => W.collapseSpectators K H (X := X ⊗ₒ Y) z) e).trans
    (W.collapse_compat K H Y _)

theorem aft_map_wl (g : Mor X Y) (x : W.pred (K ⊗ₒ X)) (H : C) :
    W.aft H (W.map (K ◁ₐ g) x) = W.map ((K ⊗ₒ H) ◁ₐ g) (W.aft H x) :=
  (W.aftHom K H).app_map g x

section

variable (hk : W.mass K = 1) (hh : W.mass H = 1) (h : W.mass (K ⊗ₒ H) = 1)

include hk in
private theorem rk_fore (x : W.pred (H ⊗ₒ X)) : rk (W.fore K x) = rk x := by
  rw [RankHom.rk_apply, fore_scale, hk, one_mul]

include hh in
private theorem rk_aft (x : W.pred (K ⊗ₒ X)) : rk (W.aft H x) = rk x := by
  rw [RankHom.rk_apply, aft_scale, hh, one_mul]

def foreEmb (hk : W.mass K = 1) :
    (W.spectate H hh).Emb (W.spectate _ h) where
  toHom := W.foreHom K H
  app_cyl Y _ x := W.fore_cyl12 K x Y
  rk_app x := by exact W.rk_fore hk x

def aftEmb (hh : W.mass H = 1) :
    (W.spectate K hk).Emb (W.spectate _ h) where
  toHom := W.aftHom K H
  app_cyl Y _ x := W.aft_cyl12 x H Y
  rk_app x := by exact W.rk_aft hh x

end

variable [W.Independent]

private theorem rk_cast (x : W.pred (K ⊗ₒ X)) (y : W.pred Y) :
    rk (show W.pred (K ⊗ₒ X ⊗ₒ Y) from (W.ten.spectate K).rect x (W.ten.lcyl K y)) = rk x * rk y :=
  ((rect_cast W.ten x y) ▸ ((W.rk_map_hom ..).trans (W.rk_rect ..)))

private theorem rk_cast' (x : W.pred X) (y : W.pred (K ⊗ₒ Y)) :
    rk (show W.pred (K ⊗ₒ X ⊗ₒ Y) from (W.ten.spectate K).rect (W.ten.lcyl K x) y) = rk x * rk y := by
  rw [← ((W.toRankPP.pull (tLeft K)).rk_map_hom (tBraid X Y) _),
    (W.ten.spectate K).braid_rect (P := (W.toRankPP.pull (tLeft K)).toPP), W.rk_cast, mul_comm]

theorem rk_double (x : W.pred (H ⊗ₒ X)) (y : W.pred (K ⊗ₒ Y)) :
    rk (W.rkCyl12 Y (W.fore K x) ⊓ W.rkCyl13 X (W.aft H y)) = rk x * rk y := by
  let S := W.toRankPP.pull (tLeft K)
  let T : TensorPP S.toPP.toRawPP := W.ten.spectate K
  let z : S.pred (H ⊗ₒ X) := W.ten.lcyl K x
  let b : S.pred (H ⊗ₒ X ⊗ₒ Y) := (T.spectate H).rect z (T.lcyl H y)
  have hb : rk b = rk x * rk y := by
    have e : b = S.map (tAssoc ..).hom (T.rect z y) :=
      rect_cast (P := S.toPP) T z y
    rw [e, S.rk_map_hom]
    exact W.rk_cast' x y
  have e : W.map (tAssoc ..).inv b =
      W.rkCyl12 Y (W.fore K x) ⊓ W.rkCyl13 X (W.aft H y) :=
    (W.collapse_compat K H).rect (X := X) (Y := Y) z (T.lcyl H y)
  rw [← e]
  exact (W.rk_map_hom (tAssoc ..).symm _).trans hb

end OAI.NumberTheory.Langlands.WireSys
