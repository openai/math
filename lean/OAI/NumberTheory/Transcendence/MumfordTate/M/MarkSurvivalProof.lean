module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkSurvival
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkFlame
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps

/-!
# Proof of survival

Extend the central class to some disk by proximity. Nonvanishing
on ordinary fibers follows after further shrinking by comparison
on the origin slot with a flame (projection to that slot at the
center agrees).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Betti Detector QProbe

local instance : CenterExcision := CenterExcision.assemblyStep

variable {ι : Type} [LinearOrder ι] [Fintype ι] {r : ℕ}

attribute [local irreducible] CxSh.Arrow.rg CxSh.god Cx.Hom.H Cell.cohNat

lemma CubeShell.proj_zeta {D : Cube ι ⥤ TopCat.{0}} (s : CubeShell r D) :
    (Cube.toBaseOrigin (D.op ⋙ sheafTheory ℤ)).H r s.zeta = s.shell.absZeta := by
  obtain ⟨y,h,e⟩ := s.isZeta
  have key : (Cube.toBaseOrigin (D.op ⋙ sheafTheory ℤ)).comp (s.includePair _) =
      (s.shell.abs _).comp (Cell.cohPairIso _ _).hom :=
    Cube.toOrigin_toPair D (sheafTheory ℤ) s.j s.factors
  rw [← e, Shell.Hsq key]
  exact congrArg ((s.shell.abs _).H _) (s.shell.existsUnique_zeta.unique h s.shell.isZeta)

namespace Beacon

variable (F : Cube ι ⥤ SchFT ℚ[X])

local notation "W" => Cube.cell F
local notation "Y" => F.obj Cube.empty

abbrev proj (G : SFT (Sp ℚ[X]) ⥤ TopCat.{0}) (n : ℤ) :
    (W).HSh G ℤ n →+ Z (G.obj Y) n :=
  (Cube.toOrigin F (G.op ⋙ sheafTheory ℤ)).H n

variable {U V : Set ℂ} {z : ℂ} {n : ℤ}

lemma proj_natural {G H : SFT (Sp ℚ[X]) ⥤ TopCat.{0}} (t : H ⟶ G) (x) :
    proj F H n (sheafCellMap W ℤ n t x) =
      restrict ((t.app Y).hom) n (proj F G n x) :=
  Shell.Hsq (Cube.toOrigin_nat F _
    (.ofNatTrans (Functor.whiskerRight (NatTrans.op t) (sheafTheory ℤ)))) x

lemma proj_eval (hz : z ∈ U) (x) :
    proj F (fiber z) n (eval W ℤ n hz x) =
      restrict (incl hz Y) n (proj F (space U) n x) :=
  proj_natural F (ev hz) x

lemma proj_step (i : V ⊆ U) (x) :
    proj F (space V) n (step W ℤ n i x) =
      restrict ((sub i).app Y).hom n (proj F (space U) n x) :=
  proj_natural F (sub i) x

lemma proj_zig {G : SFT (Sp ℚ[X]) ⥤ TopCat.{0}} {x y} (h : Cell.Zig x y) :
    ClassZig ((Cube.toOrigin F (via G ℤ)).H n x) (proj F G n y) := by
  have e := congrArg ((Cube.toOrigin F (G.op ⋙ middle ℤ)).H n) h
  exact (Shell.Hsq (Cube.toOrigin_nat F _ ((toMiddle ℤ).whisker G.op)) x).symm.trans
    (e.trans (Shell.Hsq (Cube.toOrigin_nat F _ ((constToMiddle ℤ).whisker G.op)) y))

variable [AnRegular]

lemma bright_of_zig {x : (W).HS (fiber z) ℤ n} {y} (h : Cell.Zig x y)
    (ne : rat _ n (proj F (fiber z) n y) ≠ 0) : Bright x := by
  have g := ((Y).bettiRegular (Sp.qLine z)).betSh_eq _ _ |>.mpr
    ((proj_zig F h).post (Int.castRingHom ℚ).toAddMonoidHom)
  intro e
  apply ne
  exact g.symm.trans ((congrArg _ e).trans (map_zero _))

variable {F}

/-- Center realization for the survival argument. -/
lemma centralLift (b : Beacon F r) :
    ∃ x y, b.Spark x ∧ Cell.Zig x y ∧ proj F (fiber 0) r y = b.anShell.shell.absZeta := by
  obtain ⟨x,hx⟩ := (b.existsUnique_spark ℤ).exists
  let P := (fiber 0).op ⋙ sheafTheory ℤ
  obtain ⟨y,hy⟩ := (onCube F P r).surjective b.anShell.zeta
  refine ⟨x,y,hx,(Cell.zig_map_iff F (fiber 0) x y).mpr ?_, ?_⟩
  · change Cell.Zig (X := Cube.baseCell ι) (F := F ⋙ fiber 0) (A := ℤ) (i := r)
      (onCube F (via (fiber 0) ℤ) r x) (onCube F P r y)
    rw [hy]
    exact b.anShell.zig b.regular_anShell _ hx
  · have e := b.anShell.proj_zeta
    rw [← hy] at e
    simpa only [proj, ← Cube.map_toBaseOrigin, Cx.comp_H] using! e

variable {b : Beacon F r} {d : ℚ[X]}

open CuspWitness (Flame)

def Good (b : Beacon F r) (d : ℚ[X]) (hu : 0 ∈ U) (x : E W ℤ r U) : Prop :=
  (∃ a, b.Spark a ∧ Cell.Zig a (eval W ℤ r hu x)) ∧
    Flame b d hu (proj F (space U) r x)

omit [AnRegular] in
lemma Good.res {hu : 0 ∈ U} {x} (h : Good b d hu x) (i : V ⊆ U) (hv : 0 ∈ V) :
    Good b d hv (step W ℤ r i x) := by
  rw [Good, eval_step, proj_step]
  exact ⟨h.1,h.2.res i hv⟩

lemma shrink_good [IsProper (F.obj Cube.empty).π]
    (hU : U ∈ 𝓝 0) (hu : 0 ∈ U) (x : E W ℤ r U)
    {a} (ha : b.Spark a) (hx : Cell.Zig a (eval W ℤ r hu x))
    (hy : proj F (fiber 0) r (eval W ℤ r hu x) = b.anShell.shell.absZeta)
    {l} (h : Flame b d hu l) :
    ∃ V ∈ 𝓝 0, ∃ hv : 0 ∈ V, ∃ y, Good b d hv y := by
  rw [proj_eval] at hy
  obtain ⟨V,hV,i,e⟩ := eq_space Y (A := ℤ) hU hu (hy.trans h.1.symm)
  refine ⟨V,hV,mem_of_mem_nhds hV,step W ℤ r i x,⟨a,ha,?_⟩,?_⟩
  · rw [eval_step]; exact hx
  · rw [proj_step]
    exact e.symm ▸ h.res i _

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem exists_good
    (p : ∀ i, IsProper (F.obj i).π)
    (hU : U ∈ 𝓝 0) (hu : 0 ∈ U)
    {l} (h : Flame b d hu l) :
    ∃ V ∈ 𝓝 0, ∃ hv : 0 ∈ V, ∃ y, Good b d hv y := by
  obtain ⟨a,y,ha,hy,hz⟩ := centralLift b
  obtain ⟨V,hV,hv,x,e⟩ := exists_lift W ℤ r (fun i => p i) y
  have i : U ∩ V ⊆ V := Set.inter_subset_right
  exact shrink_good (Filter.inter_mem hU hV) ⟨hu,hv⟩ (step W ℤ r i x) ha
    (by rwa [eval_step, e]) (by rwa [eval_step, e]) (h.res Set.inter_subset_left _)

theorem Good.open_disk {hu : 0 ∈ U} {x} (h : Good b d hu x) (ho : IsOpen U) :
    ∃ a, b.ShinesBright d hu a := by
  obtain ⟨a,ha,hx⟩ := h.1
  have t := (zigs W ℤ r ho).zig_shBet x
  refine ⟨(W).shBet (space U) ℤ r x,?_,fun z ne => ?_⟩
  · have e := zig_eval W r ℤ hu t
    have g := (zigs_fiber W ℤ r 0).left.1 (e.trans hx.symm)
    change b.Spark (evalB W r ℤ hu _)
    rwa [g]
  · apply bright_of_zig F (zig_eval W r ℤ z.prop t)
    rw [proj_eval]
    exact h.2.2 z.prop ne

theorem Good.disk {hu : 0 ∈ U} {x} (h : Good b d hu x) (hU : U ∈ 𝓝 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ hz : 0 ∈ closedDisk ε, ∃ a, b.ShinesBright d hz a := by
  obtain ⟨V,i,o,hv⟩ := mem_nhds_iff.mp hU
  obtain ⟨a,ha⟩ := (h.res i hv).open_disk o
  obtain ⟨ε,hp,j⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hv)
  exact ⟨ε,hp,Metric.mem_closedBall_self hp.le,_,ha.res _ j⟩

end Beacon

theorem Survival.assemblyStep [AnRegular] [QC.PSpaceCohom] [QC.GAGA] :
    Survival where
  disk proj := by
    intro r b d T projT w
    obtain ⟨U,hU,hz,l,h⟩ := w.exists_flame
    obtain ⟨_,hV,_,_,g⟩ := Beacon.exists_good (fun i => IsProjective.isProper _) hU hz h
    exact g.disk hV

end OAI.NumberTheory.Transcendence.MumfordTate.M
