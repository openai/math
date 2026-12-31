module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Floe
import OAI.NumberTheory.Langlands.AG.Specializes
public import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Dimension on the graph
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

variable {X} [ChartDimAPI R.k]

namespace Floe

open Langlands

variable (w : Floe X)

def windowY := (Y X).onSet (ptMap (proj X) ⁻¹' w.u)
abbrev look := w.windowY.ι
abbrev seek := w.look ≫ proj X

omit [ChartDimAPI R.k] in
lemma look_open : OpenImm w.look :=
  openImm_onSet (w.window.allows.preimage (continuous_ptMap _))

omit [ChartDimAPI R.k] in
lemma seek_open : OpenImm w.seek := by
  let j := (X.farm.space.onSet w.u).preimageMap (proj X)
  have : IsIso j := IsoAbove.iff_isIso.mp w.window.iso
  exact (OpenImm.of_isIso j).comp (openImm_onSet w.window.allows)

lemma shows : Charted w.windowY.space := w.calm.charted.openImm w.look_open

include w

lemma size : DimLE (Y X) (width X + 1) := by
  have d : DenseRange (ptMap w.look) := by
    change Dense (Set.range (ptMap ((Y X).onSet _).ι))
    rw [range_ptMap_onSet]
    exact w.calm.dense.mono (fun _ m => w.window.blue m)
  exact w.shows.dimLE_dense w.calm.charted d
    (w.shows.dimLE_etale X.sound.charted w.seek_open.etale w.dim)

lemma size_ice : DimLE (ice X) (width X) := by
  have := w.calm.charted.quasiSober
  have := w.calm.charted.noetherian
  obtain ⟨k,e⟩ : ∃ k : ℕ, width X = k := by
    rw [width,Layer.fdim,Nat.cast_add,← add_assoc,Layer.overhead_eq,← Nat.cast_add]
    exact ⟨_,rfl⟩
  rw [e]
  apply dim_le_iff.mpr
  intro x
  rw [← w.cube.dimCl_immersion w.calm.charted
    (ChartDimAPI.closed_immersion w.melts)]
  apply WithBot.coe_le_coe.mpr
  apply (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
  obtain ⟨y,-,yx,z,m,yz⟩ := closure_bridge (w.calm.dense (ptMap (melt X) x))
  have o : IsOpen (blue X) :=
    (((generic_open.preimage (continuous_ptMap _)).preimage
      (continuous_ptMap _)).preimage (continuous_ptMap _))
  have hy : y < ptMap (melt X) x := by
    refine lt_of_le_not_ge yx fun le => ?_
    have mm := ((Pt.le_iff.mp le).trans yz).mem_open o m
    cases x with
    | point A x p =>
      have n := (generic_point ((time X).app ((melt X).app x)) p).mp mm
      rw [melt_zero,map_zero] at n; exact n (Ideal.zero_mem _)
  refine (dimCl_add_one_le hy).trans ?_
  have d := (dimCl_le_dim y).trans w.size
  rw [e] at d
  simpa using WithBot.coe_le_coe.mp d


abbrev thaw := (w.windowY.preimage (melt X))

abbrev bare := w.thaw.ι

abbrev down := w.windowY.preimageMap (melt X)

abbrev skim := w.bare ≫ snowProj X

omit [ChartDimAPI R.k] in
lemma bare_sq : IsPullback w.bare w.down (melt X) w.look :=
  w.windowY.isPullback_preimage _

omit [ChartDimAPI R.k] in
lemma skim_sq : IsPullback w.skim w.down X.farm.spIncl w.seek :=
  w.bare_sq.paste_horiz (melt_cart X).flip

omit [ChartDimAPI R.k] in
lemma bare_open : OpenImm w.bare := w.look_open.base w.bare_sq.flip

omit [ChartDimAPI R.k] in
lemma skim_open : OpenImm w.skim := w.seek_open.base w.skim_sq.flip

lemma cooled : Charted w.thaw.space := w.cube.openImm w.bare_open

omit [ChartDimAPI R.k] in
lemma bare_range : Set.range (ptMap w.bare) = ptMap (snowProj X) ⁻¹' w.air := by
  rw [w.bare_sq.range_ptMap]
  erw [range_ptMap_onSet]
  ext p
  cases p
  rfl

end Floe
end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
