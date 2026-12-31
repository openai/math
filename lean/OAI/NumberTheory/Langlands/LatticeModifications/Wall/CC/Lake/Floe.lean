module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Ice
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Verge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tithe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Loft

import OAI.NumberTheory.Langlands.AG.Immersion
public import OAI.NumberTheory.Langlands.AG.DimensionBasic
/-!
# Special opening on a floe
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

abbrev width := X.O.fdim (S.dim + S.dim)

structure Floe where
  calm : Calm X
  sp : Charted X.farm.special.space
  closed : ClosedImm X.farm.spIncl
  sep : Separated (R.meadow S.Rung).toPt
  add {p} : IsMin p → X.farm.param.RootPoint (ptMap X.farm.spIncl p)
  dim : DimLE X.farm.space (width X + 1)
  dimSp : DimLE X.farm.special.space (width X)
  top {p : X.farm.special.space.Pt} : IsMin p → HasDim p (width X)
  u : Set X.farm.space.Pt
  window : Opening X u

lemma melt_cart :
    IsPullback (melt X) (snowProj X) (proj X) X.farm.spIncl :=
  .of_bot (melt_sq X) rfl X.P.sil.cart

variable {X} [ChartDimAPI R.k]

lemma floe [LoftAPI S] [Crewed.ClimateAPI S] [VistaAPI S] [RowsAPI R.k]
    (w : Calm X) (h : OpenImm f.meadow) (k : X.farm.Fertile (S.dim + S.dim)) :
    Nonempty (Floe X) := by
  have sp : Charted X.farm.special.space := X.sound.climate.sp
  have top {p : X.farm.special.space.Pt} (hp : IsMin p) : HasDim p (width X) := by
    rw [width,Layer.fdim,Nat.cast_add,← add_assoc,Layer.overhead_eq,← Nat.cast_add,hasDim_natCast]
    exact X.sound.pure_sp _ hp
  have iff (p q) : ptMap X.farm.spIncl p ≤ ptMap X.farm.spIncl q ↔ p ≤ q :=
    k.closed.pt.isInducing.specializes_iff
  have m p : ptMap X.farm.spIncl p ∈ X.farm.param.sec.zeroSet :=
    k.range.le ⟨_,rfl⟩
  have root (p) (hp : X.farm.param.RootPoint p) : HasDim p (width X) := by
    obtain ⟨p,rfl⟩ := k.range.ge hp.1
    apply (sp.hasDim_immersion X.sound.charted (ChartDimAPI.closed_immersion k.closed) p).mpr
    exact top (fun q le => (iff ..).mp (hp.2 (m q) ((iff ..).mpr le)))
  obtain ⟨u,o⟩ := opening w h k.dim root
  refine ⟨⟨w,sp,k.closed,h.separated.comp (VistaAPI.vista f).proper.separated, ?_, k.dim,
    k.spdim,top,u,o⟩⟩
  intro p min
  refine ⟨m _, fun q e le => ?_⟩
  obtain ⟨q,rfl⟩ := k.range.ge e
  exact (iff ..).mpr (min ((iff ..).mp le))

namespace Floe
variable (w : Floe X)
include w

lemma cube : Charted (ice X) :=
  w.calm.charted.pullback w.sp X.sound.charted (melt_cart X)

lemma melts : ClosedImm (melt X) :=
  ChartedAPI.closed_base w.closed (melt_cart X).flip

lemma clear : ClosedImm (iceSub X).ι :=
  ChartedAPI.closed_base w.calm.closed ((lake X).isPullback_preimage _).flip

omit [ChartDimAPI R.k]
def air := ptMap X.farm.spIncl ⁻¹' w.u

lemma airOpen : IsOpen w.air := w.window.allows.preimage (continuous_ptMap _)

lemma airIso : IsoAbove (snowProj X) w.air :=
  w.window.iso.base (melt_cart X)

lemma in_air {p} (h : IsMin p) : p ∈ w.air :=
  w.window.roots (w.add h)

end Floe

omit [ChartDimAPI R.k] in
def ghost (X : D.PeakBody f) : X.farm.special.space ⟶ snow X where
  app y := (y,fun _ => 0)
  naturality φ _ := Prod.ext rfl (funext fun _ => (map_zero (core.map R.p φ).hom).symm)

namespace Floe

variable (w : Floe X)
include w
open IsLocalRing

omit [ChartDimAPI R.k] in
private lemma minLift {p} (h : IsMin p) :
    ptMap (ghost X) p ∈ Set.range (ptMap (iceSub X).ι) := by
  obtain ⟨a,y,eq,e,zero⟩ := w.calm.dip (w.add h)
  obtain ⟨A,_,φ,q,bot,_,hq⟩ := perfectPoint (R:=R) (closedPoint a.A.R)
  let z := (Y X).map φ y
  have hz : point ((proj X).app z) q = ptMap X.farm.spIncl p := by
    erw [(proj X).naturality,e,point_map,hq]
    exact eq
  have t : temp X ((proj X).app z) = 0 := by
    by_contra ne
    have m : point ((proj X).app z) q ∈ airspace X :=
      (generic_point _ _).mpr fun m => ne (proj_inj (by rw [map_zero]; exact bot.le m))
    rw [hz,airspace_eq] at m
    exact m (w.add h).1
  let x : X.farm.special.space A := ⟨_,t⟩
  have ex : point x q = p := w.closed.pt.injective hz
  have vz : (vec X).app z = fun _ => 0 := by
    rw [(vec X).naturality]
    funext r
    refine proj_inj ((proj_map φ ((vec X).app y r)).trans ?_)
    erw [map_zero]
    have m : CC.proj _ ((vec X).app y r) ∈ (primeMap φ q).asIdeal := by rw [hq]; exact zero _
    exact bot.le m
  rw [← ex]
  have em : (iceSub X).mem ((ghost X).app x) := by
    change (lake X).mem ((proj X).app z,fun _ => 0)
    rw [← vz]
    exact z.property
  exact ⟨point ⟨_,em⟩ q,rfl⟩


lemma ghost_mem (x : X.farm.special.space A) :
    (iceSub X).mem ((ghost X).app x) := by
  have := w.sp.quasiSober
  obtain ⟨l,e⟩ := w.clear.exists_lift_of_dense w.sp.reduced (ghost X)
    (by
      intro p
      obtain ⟨q,h,le⟩ := pt_exists_isMin p
      exact (Pt.le_iff.mp le).mem_closed isClosed_closure (subset_closure (w.minLift h)))
  rw [← e]
  exact (l.app x).property

def gp : X.farm.special.space ⟶ ice X where
  app x := ⟨_,w.ghost_mem x⟩
  naturality φ x := Subtype.ext ((ghost X).naturality φ x)

lemma gp_proj : w.gp ≫ snowProj X = 𝟙 _ := rfl

lemma gp_min {p} (h : IsMin p) : IsMin (ptMap w.gp p) := by
  intro q le
  have := w.sp.t0
  have eq : ptMap (snowProj X) q = p := by
    have s := (Pt.le_iff.mp le).map (continuous_ptMap (snowProj X))
    erw [← ptMap_comp,w.gp_proj,ptMap_id] at s
    exact le_antisymm s (h s)
  subst p
  revert h
  clear le
  refine (byPerfect (P:=fun q => IsMin (ptMap (snowProj X) q) → ptMap w.gp (ptMap (snowProj X) q) ≤ q) ?_ q)
  intro B _ y r uniq hp
  have h := w.in_air hp
  have ey : y = w.gp.app ((snowProj X).app y) :=
    w.airIso.unique_app (fun s => (uniq s).symm ▸ h) rfl
  exact (congrArg (point · r) ey).ge


lemma gp_closed : ClosedImm w.gp :=
  .of_comp (by rw [w.gp_proj]; exact .of_isIso _) <| show Separated (snowProj X) from
    (ChartDimAPI.closed_immersion w.clear).separated.comp
      (w.sep.base (prod.isPullback ..).flip)

end Floe
end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
