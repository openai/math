module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.Payroll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Emulsion
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmQuiet
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Rect
import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Ledger cells
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open Entangle Filter Topology
open scoped Ac RankMetric
section
variable {D : Ac.{0}} [Abel D] [Measured D] {X Y : D}

variable {ι : Type} {l : Filter ι}

lemma tendsto_prod {x : ι → Sb X} {y : ι → Sb Y} {a b}
    (h : Tendsto x l (𝓝 a)) (k : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => (x i).prod (y i)) l (𝓝 (a.prod b)) := by
  rw [tendsto_iff_dist_tendsto_zero] at *
  have m := h.add k
  rw [zero_add] at m
  refine m.congr fun i => ?_
  simp only [dist_eq_rdist,rdist,gap,← Sb.prod_inf,rk_bip]
  ring

lemma tendsto_tensor [Tensor D] [TensorMeasured D] {x : ι → Sb X} {a}
    (h : Tendsto x l (𝓝 a)) (b : Sb Y) :
    Tendsto (fun i => (x i).tensor b) l (𝓝 (a.tensor b)) := by
  rw [tendsto_iff_dist_tendsto_zero] at *
  have m := h.mul_const (rk b)
  rw [zero_mul] at m
  refine m.congr fun i => ?_
  simp only [dist_eq_rdist,rdist,gap,meetTensor,sizeTensor,inf_idem]
  ring
end

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)

variable [LengthComplete D]
variable [Fintype Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [MeasurableSpace Λ] [BorelSpace Λ]
open _root_.MeasureTheory Reactor


variable {c : Col}

lemma pane_meter {s} (h : p.Trial c (w := w) s) :
    (p.meter w c).cell s = p.pane w c s :=
  (p.admit_cell h).trans (congrArg p.q (a.array_mask w c s))

lemma cell : p.exhibit.cell = p.ledger.cell := by
  funext v ℓ
  rw [← p.pane_cell]
  apply Eq.symm
  apply p.pane_meter
  have k : IsClopen {x : LeafBox Λ v | x.1 = ℓ} :=
    (isClopen_discrete {ℓ}).preimage continuous_fst
  exact ⟨k.1.measurableSet, by simp [k.frontier_eq]⟩

lemma product (w) (c d : Col) (s) :
    (p.meter w (c.plus d)).cell s = ((p.meter w c).cell s).prod ((p.meter w d).cell s) := by
  by_cases h : MeasurableSet s
  · obtain ⟨u,k⟩ := fit_set ((p.meter w (c.plus d)).measure +
      ((p.meter w c).measure + (p.meter w d).measure)) h
    refine tendsto_nhds_unique (k.left.cell.congr ?_) (tendsto_prod k.right.left.cell k.right.right.cell)
    intro i
    rw [p.pane_meter (k.left.continuity i),p.pane_meter (k.right.left.continuity i),
      p.pane_meter (k.right.right.continuity i),p.pane_prod]
  · simp [Meter.cell_not_meas _ h]

lemma across_meter {v : Tree} (r : w.pos → v.pos)
    (f : Studio.cut Z w c → Studio.cut Z v c) (cf : Continuous f)
    (e : ∀ s, p.pane v c (LeafBox.sub r ⁻¹' s) = f (p.pane w c s))
    {s} (h : MeasurableSet s) :
    (p.meter v c).cell (LeafBox.sub r ⁻¹' s) = f ((p.meter w c).cell s) := by
  have cr : Continuous (LeafBox.sub (Λ := Λ) r) := by
    unfold LeafBox.sub Function.comp
    fun_prop
  obtain ⟨u,k⟩ := fit_set ((p.meter w c).measure +
    (p.meter v c).measure.map (LeafBox.sub r)) h
  have j := k.right.preimage cr
  refine tendsto_nhds_unique (j.cell.congr ?_) (cf.continuousAt.tendsto.comp k.left.cell)
  intro i
  rw [Function.comp_apply,p.pane_meter (k.left.continuity i),p.pane_meter (j.continuity i),e]

variable [U.CI] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

lemma whited (t : Angle M U w) {s} (h : p.Trial c s) :
    (p.film t c).reg ((p.meter w c).cell s) ∧ (p.film t c).deg ((p.meter w c).cell s) = 0 := by
  obtain ⟨r,z⟩ := p.black (x := a.mask w c s)
    (fun i => ((a.good w c i).mask _).1)
    (fun i => ((a.good w c i).mask _).2)
  rw [p.pane_meter h]
  exact ⟨p.tilt_reg r.reg t,z t⟩

lemma white (t : Angle M U w) (s) :
    p.reg w c ((p.meter w c).cell s) ∧ (p.film t c).deg ((p.meter w c).cell s) = 0 := by
  classical
  by_cases h : MeasurableSet s
  · obtain ⟨u,k⟩ := fit_set (p.meter w c).measure h
    have g (A) (ha : A ∈ interior (tests w.channel)) :
        (p.film t c).reg ((p.meter w c).cell s) ∧ 0 ≤
          (p.film t c).deg ((p.meter w c).cell s) A := by
      obtain ⟨_,f⟩ := (p.all t c).closed A ha
      refine (f.level 0).mem_of_tendsto k.cell (Eventually.of_forall fun i => ?_)
      obtain ⟨r,z⟩ := p.whited t (k.continuity i)
      exact ⟨r, by simp [Chart.d,z]⟩
    have r : p.reg w c ((p.meter w c).cell s) := p.tilt_reg (g 1 one_interior).1 _
    refine ⟨r, LinearMap.ext_on ?_ (s := interior (tests w.channel)) fun A ha =>
      le_antisymm (p.nonpos t r (interior_subset ha)) (g A ha).2⟩
    exact Submodule.eq_top_of_nonempty_interior' _ ⟨1, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (isOpen_interior.mem_nhds one_interior) Submodule.subset_span)⟩
  · rw [Meter.cell_not_meas _ h]
    exact ⟨Chart.reg_bot _,Chart.deg_bot _⟩

omit [LengthComplete D] [EnergyTheory] [LimAPI] in
lemma cont_cyl [TensorMeasured D] (v) :
    Continuous (Studio.cyl (X := Z) (w := w) (c := c) v) := by
  unfold Studio.cyl
  refine (Mor.continuous_push _).comp (continuous_iff_continuousAt.mpr fun x => ?_)
  exact tendsto_tensor tendsto_id _

lemma ledger_valid [TensorMeasured D] : p.ledger.Valid p.studio where
  regular _ _ s := (p.white (still U 1) s).1
  flat _ _ r s := (p.white (still U r) s).2
  splits h := by
    obtain ⟨x,rfl,_⟩ := p.matinee h
    exact p.admit_splits x
  prod := p.product
  reindex f c _ h :=
    p.across_meter f _ (Mor.continuous_push (c.iso (Tree.reindex f _)).hom) (p.pane_route f c) h
  cylinder {w} v c _ h :=
    p.across_meter (w := w) (v := w.pair v) (c := c) Sum.inl (Studio.cyl v)
      (cont_cyl v) (p.pane_cyl v c) h

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
