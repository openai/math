module

public import OAI.NumberTheory.Langlands.WireSys.RankHom
public import OAI.NumberTheory.Langlands.TensorPP.Triple
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.Spectate

/-!
# Prepending a spectator
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] (W : WireSys C) (K : C) {H X Y : C}

/-- Enlarge an initial spectator by prepending K. -/
def fore : RankHom (W.pred (H ⊗ₒ X)) (W.pred ((K ⊗ₒ H) ⊗ₒ X)) :=
  (W.rankIso (tAssoc K H X).symm).comp (W.rankLCyl K)

@[simp] theorem fore_scale :
    (W.fore K (H := H) (X := X)).scale = W.mass K := one_mul _

theorem fore_apply (p : W.pred (H ⊗ₒ X)) :
    W.fore K p = W.map (tAssoc K H X).inv (W.ten.lcyl K p) := rfl

theorem assoc_fore (p : W.pred (H ⊗ₒ X)) :
    W.map (tAssoc K H X).hom (W.fore K p) = W.ten.lcyl K p :=
  W.map_hom_inv ..

theorem fore_map (g : Mor (H ⊗ₒ X) (H ⊗ₒ Y))
    (g' : Mor ((K ⊗ₒ H) ⊗ₒ X) ((K ⊗ₒ H) ⊗ₒ Y))
    (sq : g' ≫ₐ (tAssoc ..).hom = (tAssoc ..).hom ≫ₐ K ◁ₐ g)
    (p : W.pred (H ⊗ₒ X)) :
    W.fore K (W.map g p) = W.map g' (W.fore K p) := by
  apply (W.iso (tAssoc K H Y)).injective
  rw [PP.iso_apply, PP.iso_apply, W.assoc_fore, ← W.map_seq, sq,
    W.map_seq, W.assoc_fore, W.ten.lcyl_map]

theorem fore_map_wl (g : Mor X Y) (p : W.pred (H ⊗ₒ X)) :
    W.fore K (W.map (H ◁ₐ g) p) = W.map ((K ⊗ₒ H) ◁ₐ g) (W.fore K p) := by
  apply W.fore_map
  simpa only [tMap_aid] using tAssoc_nat (aid K) (aid H) g

theorem fore_lcyl (q : W.pred X) :
    W.fore K (W.ten.lcyl H q) = W.ten.lcyl (K ⊗ₒ H) q := by
  apply (W.iso (tAssoc K H X)).injective
  rw [PP.iso_apply, PP.iso_apply, W.assoc_fore, W.ten.assoc_lcyl]

theorem fore_cyl12 (p : W.pred (H ⊗ₒ X)) (Y : C) :
    W.fore K (W.ten.cyl12 Y p) = W.ten.cyl12 Y (W.fore K p) := by
  apply (W.iso (tAssoc K H _)).injective
  rw [PP.iso_apply, PP.iso_apply, W.assoc_fore]
  unfold TensorPP.cyl12
  rw [W.ten.lcyl_map, W.ten.lcyl_cyl_eq, ← W.assoc_fore K p, TensorPP.cyl12,
    W.ten.cyl_map, ← W.map_seq, ← W.map_seq, ← W.map_seq, tPentagon]

theorem fore_cyl13 (p : W.pred (H ⊗ₒ X)) (Y : C) :
    W.fore K (W.ten.cyl13 Y p) = W.ten.cyl13 Y (W.fore K p) := by
  unfold TensorPP.cyl13
  rw [W.fore_map_wl, W.fore_cyl12]

end OAI.NumberTheory.Langlands.WireSys
