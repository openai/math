module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.CoefficientFields
import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.CuspSections
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkSurvivalProof
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
import OAI.NumberTheory.Transcendence.Curves.Punctured
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Survival and flashing

Survival: port of `One/M/Mark/SurvivalProof`.

Also: extension of the central class, and path orbit, in general,
without cusp witness assumptions.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Topology

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open MumfordTate.M Betti MumfordTate.M.Detector FiniteMeasurement FiniteMeasurement.Margin

namespace Lumen

local instance : CenterExcision := CenterExcision.assemblyStep

variable {ι : Type} [LinearOrder ι] [Fintype ι] {r : ℕ}

attribute [local irreducible] CxSh.Arrow.rg CxSh.god Cx.Hom.H Cell.cohNat

variable {k₀ : Type} [Field k₀] [Oriole k₀]
local notation "emb" => Oriole.embedding (k₀ := k₀)

variable (F : Cube ι ⥤ SchFT k₀[X])

local notation "W" => Cube.cell F
local notation "Y" => F.obj Cube.empty

abbrev proj (G : SFT (Sp k₀[X]) ⥤ TopCat.{0}) (n : ℤ) :
    (W).HSh G ℤ n →+ Z (G.obj Y) n :=
  (Cube.toOrigin F (G.op ⋙ sheafTheory ℤ)).H n

variable {U V : Set ℂ} {z : ℂ} {n : ℤ}

omit [Oriole k₀] in
lemma proj_natural {G H : SFT (Sp k₀[X]) ⥤ TopCat.{0}} (t : H ⟶ G) (x) :
    proj F H n (sheafCellMap W ℤ n t x) =
      restrict ((t.app Y).hom) n (proj F G n x) :=
  Shell.Hsq (Cube.toOrigin_nat F _
    (.ofNatTrans (Functor.whiskerRight (NatTrans.op t) (sheafTheory ℤ)))) x

lemma proj_eval (hz : z ∈ U) (x) :
    proj F (fiber emb z) n (eval emb W ℤ n hz x) =
      restrict (incl emb hz Y) n (proj F (space emb U) n x) :=
  proj_natural F (ev emb hz) x

lemma proj_step (i : V ⊆ U) (x) :
    proj F (space emb V) n (step emb W ℤ n i x) =
      restrict ((sub emb i).app Y).hom n (proj F (space emb U) n x) :=
  proj_natural F (sub emb i) x

omit [Oriole k₀] in
lemma proj_zig {G : SFT (Sp k₀[X]) ⥤ TopCat.{0}} {x y} (h : Cell.Zig x y) :
    ClassZig ((Cube.toOrigin F (via G ℤ)).H n x) (proj F G n y) := by
  have e := congrArg ((Cube.toOrigin F (G.op ⋙ middle ℤ)).H n) h
  exact (Shell.Hsq (Cube.toOrigin_nat F _ ((toMiddle ℤ).whisker G.op)) x).symm.trans
    (e.trans (Shell.Hsq (Cube.toOrigin_nat F _ ((constToMiddle ℤ).whisker G.op)) y))

variable [AnRegular]

lemma bright_of_zig {x : (W).HS (fiber emb z) ℤ n} {y} (h : Cell.Zig x y)
    (ne : rat _ n (proj F (fiber emb z) n y) ≠ 0) : Bright x := by
  have g := ((Y).bettiRegular (point emb z)).betSh_eq _ _ |>.mpr
    ((proj_zig F h).post (Int.castRingHom ℚ).toAddMonoidHom)
  intro e
  apply ne
  exact g.symm.trans ((congrArg _ e).trans (map_zero _))

variable {F}

/-- Center realization for the survival argument. -/
lemma centralLift (b : Beacon F r) :
    ∃ x y, Spark emb b x ∧ Cell.Zig x y ∧ proj F (fiber emb 0) r y = (anShell emb b).shell.absZeta := by
  obtain ⟨x,hx⟩ := (Hot.existsUnique_spark emb b ℤ).exists
  let P := (fiber emb 0).op ⋙ sheafTheory ℤ
  obtain ⟨y,hy⟩ := (onCube F P r).surjective (anShell emb b).zeta
  refine ⟨x,y,hx,(Cell.zig_map_iff F (fiber emb 0) x y).mpr ?_, ?_⟩
  · change Cell.Zig (X := Cube.baseCell ι) (F := F ⋙ fiber emb 0) (A := ℤ) (i := r)
      (onCube F (via (fiber emb 0) ℤ) r x) (onCube F P r y)
    rw [hy]
    exact (anShell emb b).zig (Hot.regular_anShell emb b) _ hx
  · have e := (anShell emb b).proj_zeta
    rw [← hy] at e
    simpa only [proj, ← Cube.map_toBaseOrigin, Cx.comp_H] using! e

variable {b : Beacon F r} {d : k₀[X]}

open CuspWitnessK (Flame)

def Good (b : Beacon F r) (d : k₀[X]) (hu : 0 ∈ U) (x : E emb W ℤ r U) : Prop :=
  (∃ a, Spark emb b a ∧ Cell.Zig a (eval emb W ℤ r hu x)) ∧
    Flame b d hu (proj F (space emb U) r x)

omit [AnRegular] in
lemma Good.res {hu : 0 ∈ U} {x} (h : Good b d hu x) (i : V ⊆ U) (hv : 0 ∈ V) :
    Good b d hv (step emb W ℤ r i x) := by
  rw [Good, eval_step, proj_step]
  exact ⟨h.1,h.2.res i hv⟩

lemma shrink_good [IsProper (F.obj Cube.empty).π]
    (hU : U ∈ 𝓝 0) (hu : 0 ∈ U) (x : E emb W ℤ r U)
    {a} (ha : Spark emb b a) (hx : Cell.Zig a (eval emb W ℤ r hu x))
    (hy : proj F (fiber emb 0) r (eval emb W ℤ r hu x) = (anShell emb b).shell.absZeta)
    {l} (h : Flame b d hu l) :
    ∃ V ∈ 𝓝 0, ∃ hv : 0 ∈ V, ∃ y, Good b d hv y := by
  rw [proj_eval] at hy
  obtain ⟨V,hV,i,e⟩ := eq_space emb Y (A := ℤ) hU hu (hy.trans h.1.symm)
  refine ⟨V,hV,mem_of_mem_nhds hV,step emb W ℤ r i x,⟨a,ha,?_⟩,?_⟩
  · rw [eval_step]; exact hx
  · rw [proj_step]
    exact e.symm ▸ h.res i _

theorem exists_good
    (p : ∀ i, IsProper (F.obj i).π)
    (hU : U ∈ 𝓝 0) (hu : 0 ∈ U)
    {l} (h : Flame b d hu l) :
    ∃ V ∈ 𝓝 0, ∃ hv : 0 ∈ V, ∃ y, Good b d hv y := by
  obtain ⟨a,y,ha,hy,hz⟩ := centralLift b
  obtain ⟨V,hV,hv,x,e⟩ := exists_lift emb W ℤ r (fun i => p i) y
  have i : U ∩ V ⊆ V := Set.inter_subset_right
  exact shrink_good (Filter.inter_mem hU hV) ⟨hu,hv⟩ (step emb W ℤ r i x) ha
    (by erw [eval_step, e]; assumption) (by erw [eval_step, e]; assumption) (h.res Set.inter_subset_left _)

theorem Good.open_disk {hu : 0 ∈ U} {x} (h : Good b d hu x) (ho : IsOpen U) :
    ∃ a, Shines emb b hu a ∧ ∀ z : U, (point emb z).toRingHom d ≠ 0 →
      Bright (evalB emb W r ℤ z.prop a) := by
  obtain ⟨a,ha,hx⟩ := h.1
  have t := (zigs emb W ℤ r ho).zig_shBet x
  refine ⟨(W).shBet (space emb U) ℤ r x,?_,fun z ne => ?_⟩
  · have e := zig_eval emb W r ℤ hu t
    have g := (zigs_fiber emb W ℤ r 0).left.1 (e.trans hx.symm)
    change Spark emb b (evalB emb W r ℤ hu _)
    rwa [g]
  · apply bright_of_zig F (zig_eval emb W r ℤ z.prop t)
    rw [proj_eval]
    exact h.2.2 z.prop ne

end Lumen

theorem SurvivalK.of_hypotheses [AnRegular] [QC.PSpaceCohom] [QC.GAGA] :
    SurvivalK := by
  intro _ k₀ _ _ ζ n r S T projT w
  let : Oriole k₀ := ⟨ζ⟩
  have proj := S.projective
  obtain ⟨U,hU,hz,l,h⟩ := w.exists_flame
  obtain ⟨_,hV,_,_,g⟩ := Lumen.exists_good (fun i => IsProjective.isProper _) hU hz h
  obtain ⟨V,i,o,hv⟩ := mem_nhds_iff.mp hV
  obtain ⟨a,ha,hb⟩ := (g.res i hv).open_disk o
  obtain ⟨ε,hp,j⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hv)
  have hz := Metric.mem_closedBall_self (x := (0:ℂ)) hp.le
  refine ⟨ε,hp,fun z sz => ?_⟩
  have sz' : (z : ℂ) ∈ Metric.closedBall 0 ε := by simpa using sz
  refine ⟨_,S.fromCusp_eval (ha.res hz j) sz',?_⟩
  change Bright (evalB ζ S.cell r ℤ sz' (stepB ζ S.cell r ℤ j a))
  rw [eval_stepB]
  exact hb ⟨_,j sz'⟩ (by simpa [point] using! S.on_plane z)

/-! ## Flashing -/

namespace Flare

open Curves

variable {n r : ℕ} {A : Type} [CommRing A]
  (S : Scene n r A) (s : A →+* ℂ)

section Paths
open Set Metric

-- As in Arcs/Surface/Primitive
lemma smallDisk (P : Finset ℂ) {R : ℝ} (h : 0 < R) :
    IsPathConnected (ball 0 R ∩ Curves.U P) := by
  let u : OpenPartialHomeomorph ℂ ℂ := .univBall 0 R
  let e : ℂ ≃ₜ ball (0 : ℂ) R :=
    (Homeomorph.Set.univ _).symm.trans <|
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source 0 R)).symm.trans <|
    u.toHomeomorphSourceTarget.trans <|
    Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target 0 h)
  change IsPathConnected (_ ∩ (P : Set ℂ)ᶜ)
  rw [← Subtype.image_preimage_val]
  apply IsPathConnected.image _ continuous_subtype_val
  rw [← e.isPathConnected_preimage, preimage_compl, preimage_compl]
  exact ((P.finite_toSet.countable.preimage Subtype.val_injective).preimage
    e.injective).isPathConnected_compl_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by simp))

lemma closed_disk (P : Finset ℂ) {R : ℝ} (h : 0 < R) :
    IsPathConnected (closedBall 0 R ∩ Curves.U P) := by
  obtain ⟨x,hx,g⟩ := smallDisk P h
  refine ⟨x,⟨ball_subset_closedBall hx.1,hx.2⟩,fun y hy => ?_⟩
  obtain ⟨δ,hδ,i⟩ := Metric.isOpen_iff.mp P.finite_toSet.isClosed.isOpen_compl y hy.2
  have hy' : y ∈ closure (ball 0 R) := by rw [closure_ball 0 h.ne']; exact hy.1
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hy' (ball y δ) isOpen_ball (mem_ball_self hδ)
  refine ((g ⟨hz',i hz⟩).mono (inter_subset_inter_left _ ball_subset_closedBall)).trans ?_
  have conv := (convex_closedBall (0:ℂ) R).inter (convex_ball y δ)
  have ym : y ∈ closedBall 0 R ∩ ball y δ := ⟨hy.1,mem_ball_self hδ⟩
  exact ((conv.isPathConnected ⟨_,ym⟩).joinedIn _ ⟨ball_subset_closedBall hz',hz⟩ y ym).mono
    (inter_subset_inter_right _ i)

variable {s}

lemma disk_pos {ε : ℝ} {w : S.plane s} (h : (w : ℂ) ∈ closedBall 0 ε) : 0 < ε :=
  (dist_pos.mpr (S.not_zero w)).trans_le h

lemma carry [StiffGeometry] {ε : ℝ} (x : S.Over s (closedBall 0 ε) ℤ)
    {z w : S.plane s} (hz : (z : ℂ) ∈ closedBall 0 ε) (hw : (w : ℂ) ∈ closedBall 0 ε) :
    ∃ p : πpath z w, S.tr s ℤ p (S.eval s ℤ hz x) = S.eval s ℤ hw x := by
  obtain ⟨p,hp⟩ := (closed_disk (S.poles s) (disk_pos S hz)).joinedIn _ ⟨hz,z.prop⟩ _ ⟨hw,w.prop⟩
  let q : Path z w :=
    ⟨⟨fun t => ⟨_,(hp t).2⟩,p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩
  refine ⟨.mk q,(S.stiff s).tr_ev ℤ r q (probe s _) ⟨fun t => ⟨_,(hp t).1⟩,p.continuous.subtype_mk _⟩
    (fun _ => rfl) (t₀ := ⟨_,hz⟩) (t₁ := ⟨_,hw⟩)
    (Subtype.ext p.source) (Subtype.ext p.target) (e₀ := rfl) (e₁ := rfl) x⟩

end Paths

lemma proper (i) : IsProper (S.cell.X i).π :=
  have : IsProjective (S.cell.X i).π := S.projective i
  IsProjective.isProper _

variable [AnRegular]

lemma disk :
    ∃ ε : ℝ, 0 < ε ∧ ∃ hε : (0 : ℂ) ∈ Metric.closedBall 0 ε,
      ∃ y : S.Over s (Metric.closedBall 0 ε) ℤ, Shines s S.beacon hε y := by
  obtain ⟨x,hx⟩ := (Hot.existsUnique_spark s S.beacon ℤ).exists
  obtain ⟨U,hU,hu,y,rfl⟩ := exists_liftB s S.cell r ℤ (proper S) x
  obtain ⟨ε,hp,i⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  have hy : Shines s S.beacon hu y := hx
  exact ⟨ε,hp,Metric.mem_closedBall_self hp.le,_,hy.res _ i⟩

variable [StiffGeometry]

lemma exists_fromCusp (z : S.plane s) : ∃ v, S.FromCusp s z v := by
  obtain ⟨ε,hp,_,_,hy⟩ := disk S s
  obtain ⟨w,hw,_⟩ := closed_disk (S.poles s) hp
  let p : πpath (⟨w,hw.2⟩ : S.plane s) z := .mk (PathConnectedSpace.somePath ..)
  exact ⟨_,(S.fromCusp_eval hy hw.1).tr p⟩

lemma orbit {z w : S.plane s} {v v'}
    (h : S.FromCusp s z v) (h' : S.FromCusp s w v') :
    ∃ p : πpath z w, S.tr s ℤ p v = v' := by
  obtain ⟨ε,hε,x,hx,b,hb,p,rfl⟩ := h
  obtain ⟨δ,hδ,y,hy,c,hc,q,rfl⟩ := h'
  obtain ⟨r',hr',i⟩ := Metric.mem_nhds_iff.mp (nearby s S.cell r ℤ (proper S)
    (Metric.closedBall_mem_nhds _ (disk_pos S hb))
    (Metric.closedBall_mem_nhds _ (disk_pos S hc)) hε hδ x y
    ((Hot.existsUnique_spark s S.beacon ℤ).unique hx hy))
  obtain ⟨d,hd,_⟩ := smallDisk (S.poles s) hr'
  let t : S.plane s := ⟨d,hd.2⟩
  obtain ⟨hu,hv,e⟩ := i hd.1
  change S.eval s ℤ hu x = S.eval s ℤ hv y at e
  obtain ⟨u,eu⟩ := carry S x hb (w := t) hu
  obtain ⟨v,ev⟩ := carry S y (z := t) hv hc
  refine ⟨p.symm.trans (u.trans (v.trans q)),?_⟩
  rw [S.tr_trans, S.tr_trans, S.tr_trans, S.tr_symm]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, eu]
  rw [e,ev]

end Flare

theorem Flashes.of_hypotheses [AnRegular] : Flashes where
  disk S s := Flare.disk S s
  exists_fromCusp S s := Flare.exists_fromCusp S s
  orbit := Flare.orbit _ _

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
