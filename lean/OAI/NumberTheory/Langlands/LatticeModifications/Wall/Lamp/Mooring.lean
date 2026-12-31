module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Coil
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glint
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Broad
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Realising a reel node as special fibre

Used by Backed.moorage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands

open _root_.CategoryTheory Langlands.AG Space Ordnance

namespace Lamp.Mooring

variable {R : Roster} {S : Shape R} {l : ℕ} {T : Trait S}
  (M : Model (.plain S l) T) (r : Reed S) (k : l ≤ r.level)

abbrev ambient := M.reindex (r.layer.forgetPlain k) rfl

abbrev stem : (ambient M r k).Map M := M.reindexMap _ _

lemma valid [ChartedAPI R.k] (v : M.Valid) (h : r.layer.Valid) :
    (ambient M r k).Valid := by
  refine v.reindex _ _ h ?_
  exact (((r.layer.forgetPlain k).broad h v.layer rfl).base (M.reindex_square _ _).flip).isOpenMap

abbrev dry := (ambient M r k).special.map ≫ r.openDry

lemma via_sq :
    IsPullback (stem M r k).special.map (dry M r k) M.lug.map (r.focus k) := by
  refine ((stem M r k).special_pullback (M.reindex_square _ _)).paste_vert
    (v₂₁ := r.openDry) (v₂₂ := (Layer.plain S l).spBase) ?_
  refine .of_vert_isIso ⟨?_⟩
  exact hom_ext fun _ x => congrArg ((S.forget _).app) (r.dry_over x).symm

abbrev via : (M.lug.twist r k).space ≅ (ambient M r k).special.space :=
  (M.lug.twist_pullback k).isoIsPullback _ _ (via_sq M r k)

@[reassoc] lemma via_stem :
    (via M r k).hom ≫ (stem M r k).special.map = M.lug.twistMap k :=
  IsPullback.isoIsPullback_hom_fst ..

lemma via_dry :
    (via M r k).hom ≫ dry M r k = (M.lug.twist r k).map :=
  IsPullback.isoIsPullback_hom_snd ..

lemma via_eqv :
    (M.lug.twist r k).act.Equivariant (ambient M r k).special.act (via M r k).hom := by
  refine .of_two (via_sq M r k) (stem M r k).special.equivariant
    ((ambient M r k).special.equivariant.trans r.openDry_equivariant) ?_ ?_ le_rfl
  · rw [via_stem]
    exact M.lug.twist_equivariant k
  · rw [via_dry]
    exact (M.lug.twist r k).equivariant

abbrev incl := (via M r k).hom ≫ (ambient M r k).spIncl

lemma incl_eqv :
    (M.lug.twist r k).act.Equivariant (ambient M r k).act (incl M r k) :=
  (via_eqv M r k).trans (ambient M r k).equivariant_spIncl

private lemma special_sq {O : Layer S} (N : Model O T) :
    IsPullback N.spIncl N.special.map N.map O.spIncl :=
  pb.isPullback ..

lemma incl_sq :
    IsPullback (incl M r k) ((via M r k).hom ≫ (ambient M r k).special.map)
      (ambient M r k).map r.layer.spIncl := by
  refine (special_sq (ambient M r k)).of_iso (via M r k).symm
    (.refl _) (.refl _) (.refl _) ?_ ?_ rfl rfl
  · exact ((via M r k).inv_hom_id_assoc _).symm
  · exact ((via M r k).inv_hom_id_assoc _).symm

lemma incl_closed [LandAPI S] (h : r.layer.Valid) : ClosedImm (incl M r k) :=
  h.habit.closed.base (incl_sq M r k).flip

lemma incl_range [LandAPI S] (h : r.layer.Valid) :
    Set.range (ptMap (incl M r k)) = (ambient M r k).genericᶜ := by
  rw [(incl_sq M r k).range_ptMap, h.habit.range]
  rfl

lemma incl_stem :
    incl M r k ≫ (stem M r k).map = M.lug.twistMap k ≫ M.spIncl := by
  exact (congrArg ((via M r k).hom ≫ ·) (stem M r k).comm.symm).trans
    (congrArg (· ≫ M.spIncl) (via_stem M r k))

variable {M}

def drape (D : Drape M) : EStamp (ambient M r k).gd :=
  D.e.pull (M.reindex_equivariant _ _).map

lemma supp [LandAPI S] (h : r.layer.Valid) (D : Drape M) :
    (drape r k D).supp ⊆ Set.range (ptMap (incl M r k)) := by
  have vert : (drape r k D).Vertical (ambient M r k).param :=
    EStamp.Vertical.pull _ D.vertical (Model.reindex_away ..)
  rw [incl_range M r k h, Model.generic_eq, compl_compl]
  intro p
  induction p using Pt.inductionField with
  | point K x =>
    intro hp
    rw [QC.Sec.zeroSet_field]
    by_contra h
    have top := vert x (isUnit_iff_ne_zero (G₀ := K) |>.mpr h)
    exact hp ((QIdeal.val_eq_top _ x).mp top ⊥)

lemma restrict (D : Drape M) :
    (drape r k D).pull (incl_eqv M r k).map = D.spiral r k :=
  ((incl_eqv M r k).pull_stamp _
    ((M.lug.twist_equivariant k).trans M.equivariant_spIncl) D.e (incl_stem M r k)).trans
    ((M.lug.twist_equivariant k).pull_stamp _ _ D.e rfl).symm

end Lamp.Mooring

namespace Lamp.Mooring
variable {R : Roster} {S : Shape R} {l : ℕ} {A : Ordnance S}
  {M : Model (.plain S l) A.T} {r : Reed S} (k : l ≤ r.level)
  {X : A.Cell r.layer} (q : X.Over M)

lemma square {T} (M : Model (.plain S l) T) :
    IsPullback (stem M r k).map (ambient M r k).map M.map (r.layer.forgetPlain k).map :=
  M.reindex_square _ _

def transfer : X.M.space ⟶ (ambient M r k).space :=
  (square k M).lift q.map.map X.M.map (by rw [q.map.over,q.layer_eq])

@[reassoc] lemma transfer_stem :
    transfer k q ≫ (stem M r k).map = q.map.map :=
  (square k M).lift_fst ..

@[reassoc] lemma transfer_map :
    transfer k q ≫ (ambient M r k).map = X.M.map :=
  (square k M).lift_snd ..

lemma transfer_eqv : X.M.act.Equivariant (ambient M r k).act (transfer k q) :=
  .of_two (square k M) (M.reindex_equivariant ..) (ambient M r k).equivariant
    (by rw [transfer_stem]; exact q.equivariant)
    (by rw [transfer_map]; exact X.M.equivariant)
    le_rfl

lemma preimage :
    ptMap (transfer k q) ⁻¹' Set.range (ptMap (incl M r k)) =
      Set.range (ptMap X.M.spIncl) := by
  rw [(incl_sq M r k).range_ptMap, (special_sq X.M).range_ptMap]
  ext
  simp only [Set.mem_preimage, ← ptMap_comp, transfer_map]

private lemma base :
    q.projToTwist r (.down r) k ≫ (via M r k).hom ≫ (ambient M r k).special.map =
      X.M.special.map := by
  erw [← cancel_mono r.openDry, Category.assoc, Category.assoc]
  erw [via_dry]
  exact q.proj_snd ..

private lemma transfer_comm :
    X.M.spIncl ≫ transfer k q = q.projToTwist r (.down r) k ≫ incl M r k := by
  apply (square k M).hom_ext
  · erw [Category.assoc, transfer_stem, Category.assoc, incl_stem, ← q.map.comm]
    exact (congrArg (· ≫ M.spIncl) (q.proj_fst r (.down r) k)).symm
  · erw [Category.assoc, transfer_map, (special_sq X.M).w,
      Category.assoc, (incl_sq M r k).w]
    exact (congrArg (· ≫ r.layer.spIncl) (base k q)).symm

lemma together :
    Together (X.M.gdSp.trans (transfer_eqv k q).map)
      ((q.projToTwist_equivariant r (.down r) k).map.trans (incl_eqv M r k).map) :=
  (X.M.equivariant_spIncl.together_trans (transfer_eqv k q)).trans
    ((Reframe.Equivariant.together _ _ (transfer_comm k q)).trans
      (Reframe.Equivariant.together_trans ..).symm)

end Lamp.Mooring

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
