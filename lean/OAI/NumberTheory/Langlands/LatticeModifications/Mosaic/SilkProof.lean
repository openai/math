module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.TopTestLaw.TopTest
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Silk
public import OAI.NumberTheory.Langlands.LatticeModifications.VelvetAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.BSCourt
public import OAI.NumberTheory.Langlands.LatticeModifications.ThreadLaws
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.TwillSplitting

/-!
# Silk via legitimate Velvet
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open AG _root_.CategoryTheory

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w) [Finite E]
open Space

variable [ChowBM k] [Biv (Space k)] [Orientation k] [TileOrientation p k n E]
  {X : Space k} {x : X ⟶ a.tile p k} {z : pt k ⟶ latSpace p k n E}
  (P : IsPullback x (toPt _) (a.tileBase p k) z)

private structure Chart (g : X ⟶ a.velvet k) : Prop where
  equiv : BEquiv g
  post : ((a.tileOrient p k).base P).post g
    (show g ≫ toPt _ = _ from Subsingleton.elim ..) = flatOp (toPt _)
  tint (i : Fin w.length) : A.pull g (c1 (a.ruff k i)) = a.tint p k x i

open MvPolynomial

private lemma chart_dye {g : X ⟶ a.velvet k} (h : a.Chart p k P g) (χ) :
    a.dye p k x χ = A.pull g (aeval (fun i => c1 (a.ruff k i)) χ) := by
  rw [dye, ← AlgHom.comp_apply, comp_aeval]
  simp_rw [h.tint]

variable [Grass.API] [ThreadLaws p k n E] [FlatBasic k] [GrassChowAPI k] [ChernAPI k]

private lemma chart_legit
    {f : a.velvet k ⟶ a.Carpet (fun e => (QC.pull z).obj (latSpace.red p k n e))}
    (h : a.LegitVelvet _ f) :
    ∃ g, g ≫ f ≫ a.spool _ z = x ≫ a.thread p k ∧ a.Chart p k P g := by
  have := h.1
  let M := latSpace.red p k n (E := E)
  have Q : IsPullback (f ≫ a.spool M z) (toPt _) (a.loom M) z := by
    exact (a.spool_square M z).of_iso (asIso f).symm (.refl _) (.refl _) (.refl _) (by simp)
      (Subsingleton.elim ..) (by simp) (by simp)
  obtain ⟨g,hg,hw⟩ := Q.exists_lift (x ≫ a.thread p k) (toPt _)
    (by rw [Category.assoc, thread_base, P.w])
  obtain ⟨e,eq⟩ := a.thread_post_base p k P Q hg.symm hw
  refine ⟨g,hg,e,eq,?_⟩
  intro i
  obtain ⟨b,hb,hfactor,hi⟩ := a.cover i
  obtain ⟨j,rfl⟩ := b.exists_edge hi
  have active : (b.step j).factor = b.factor := by rw [b.step_factor,hfactor]
  let c : a.Block := ⟨b,hb⟩
  have t := a.strand_tint p k x (a.fixed_pale p k x P.w) c j active
  rw [← hg,A.pull_comp,A.pull_comp,← chern_pull (a.hasRank_strand ..).isBundle] at t
  change A.pull g (A.pull f (chern (a.strand _ c j).obj 1)) = _ at t
  rw [h.2 _ _ active] at t
  split_ifs at t
  · exact t
  · rw [map_neg,neg_inj] at t
    exact t

theorem silk_legit
    {f : a.velvet k ⟶ a.Carpet (fun e =>
      (QC.pull (latSpace.stdHom p k n E)).obj (latSpace.red p k n e))}
    (h : a.LegitVelvet _ f) :
    ∃ g, g ≫ f ≫ a.spool _ _ = a.mossTile p k ≫ a.thread p k ∧ a.Silk p k g := by
  obtain ⟨g,hg,a,b,c⟩ := a.chart_legit p k (a.moss_pb p k) h
  exact ⟨g,hg,a,b,c⟩

open CategoryTheory.Limits in
omit [Grass.API] in
private lemma equiv_sur {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
    [ProperCancel C] {X Y : C} {f : X ⟶ Y} (h : BEquiv f) (r : A X) :
    A.pull f (h.op.integral r) = r := by
  refine A.ext ?_
  intro T _ u x
  obtain ⟨V,v,j,Q⟩ := obtain_pb f (u ≫ f)
  have := h.proper.rep Q
  have hj := h.proper.base Q
  obtain ⟨i,hi,hw⟩ := Q.exists_lift u (𝟙 _) (Category.id_comp _).symm
  have g : BProper i := .of_comp (by rw [hw]; exact .iso _) hj.rep
  have inv (y) : push j (push i y) = y := by rw [← push_comp g hj,hw,push_id]
  have eq : h.op.act Q x = push i x := (h.bijective Q).1 (by rw [h.push_op,inv])
  rw [A.cap_pull,Op.cap_integral _ h.proper Q,eq,A.cap_push g,hi,inv]

variable [VelvetAPI k]

private lemma chart : ∃ g, a.Chart p k P g := by
  obtain ⟨f,h⟩ := VelvetAPI.legit a _ (fun e => (latSpace.hasRank_red ..).pull z)
  obtain ⟨g,-,c⟩ := a.chart_legit p k P h
  exact ⟨g,c⟩

variable (n E) in
theorem mossVelvetLaw : MossVelvetLaw p k n E where
  silk a := by
    obtain ⟨g,b,c,d⟩ := a.chart p k (a.moss_pb p k)
    exact ⟨g,b,c,d⟩

variable [Rialto.CourtAPI] [Rialto.MassAPI k]

private lemma chart_mass (χ) :
    ((a.tileOrient p k).base P).integral (a.dye p k x χ) =
      (flatOp (toPt (a.velvet k))).integral (aeval (fun i => c1 (a.ruff k i)) χ) := by
  obtain ⟨g,h⟩ := a.chart p k P
  rw [a.chart_dye p k P h,← h.post,
    Op.integral_post _ (a.velvet_panorama k).bproper h.equiv.proper]

variable (n E) in
theorem mossLaw [ProperCancel (Space k)] : MossLaw p k n E where
  represent a _ _ _ P _ _ h := by
    obtain ⟨g,c⟩ := a.chart p k P
    have d := c.equiv.op_degree.integral h
    rw [zero_add] at d
    obtain ⟨χ,e,t⟩ := (a.velvet_panorama k).generate d
    exact ⟨χ,e,by rw [a.chart_dye p k P c,t,equiv_sur]⟩
  integral_eq a _ _ _ P χ :=
    (a.chart_mass p k P χ).trans (a.chart_mass p k (a.moss_pb p k) χ).symm

variable (n E) in
theorem topTestLaw [ProperCancel (Space k)] : TopTestLaw p k n E where
  top_test a _ _ _ P u h hz := by
    obtain ⟨g,c⟩ := a.chart p k P
    have d := c.equiv.op_degree.integral h
    rw [zero_add] at d
    have e := equiv_sur c.equiv u
    rw [← e, (a.velvet_panorama k).top_test d _, map_zero]
    rw [← c.post,
      Op.integral_post _ (a.velvet_panorama k).bproper c.equiv.proper,
      e, hz]

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
