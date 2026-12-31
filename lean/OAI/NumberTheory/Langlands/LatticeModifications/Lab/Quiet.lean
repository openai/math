module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench
public import Mathlib.Analysis.Convex.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler
import OAI.NumberTheory.Langlands.Price.Continuation
import OAI.NumberTheory.Langlands.Euler.Taylor

/-!
# Quiet directions

Price and fare are constant along quiet directions; propagate
constant charge through the tube by price separation. Thus
admissibility whenever the projected route meets the interior.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

open Euler _root_.Filter Topology

variable {ι κ ν : Type} {L : Lab ι} {M : Lab κ} {C D : TriCat} {d e : ℕ}

theorem convex_tube (L : Lab ι) : Convex ℝ L.tube := by
  intro x hx y hy a b ha hb hab
  rw [mem_tube,map_add,map_smul,map_smul]
  rcases ha.eq_or_lt with rfl|ha
  · simp at hab
    simpa [hab]
  exact (Pos.smul hx ha).add_nn ((Pos.nn hy).smul hb)

namespace Chart

variable [Finite ι] {P : L.Chart C} {Q : M.Chart D}
variable {v u z w : ι → ℂ}

theorem quiet_zero (P : L.Chart C) : P.Quiet 0 :=
  fun X => by simp

namespace Quiet

theorem add (h : P.Quiet v) (g : P.Quiet u) : P.Quiet (v + u) :=
  fun X => by simp [h X,g X]

theorem neg (h : P.Quiet v) : P.Quiet (-v) :=
  fun X => by simp [h X]

theorem smul (h : P.Quiet v) (r : ℂ) : P.Quiet (r • v) :=
  fun X => by simp [h X]

theorem real_smul (h : P.Quiet v) (r : ℝ) : P.Quiet (r • v) := by
  simpa using h.smul r

theorem ic_of_silent {x : ι → ℝ} (h : P.Silent x) : P.Quiet (ic x) :=
  Quiet.smul h _

theorem equal_eval (h : P.Quiet (w-z)) (X) :
    MvPolynomial.eval (-z) (P.χ X) = MvPolynomial.eval (-w) (P.χ X) := by
  conv => rhs; rw [← (shiftBy_eq_iff ..).mpr (h X)]
  rw [eval_shiftBy]
  congr 2
  abel

theorem price (h : P.Quiet (w-z)) (b : P.Bench d) (hz : z ∈ L.tube) (hw : w ∈ L.tube) :
    P.price z = P.price w := by
  let s := {y | y ∈ L.tube ∧ P.Quiet (y-z)}
  have cv : Convex ℝ s := by
    intro y hy x hx a c ha hc eq
    exact ⟨L.convex_tube hy.1 hx.1 ha hc eq,
      by simpa [smul_sub, sub_add_sub_comm, ← add_smul,eq] using
        (hy.2.real_smul a).add (hx.2.real_smul c)⟩
  have zz : z ∈ s := ⟨hz, by simpa using P.quiet_zero⟩
  refine Price.eq_of_preconnected cv.isPreconnected
    (p := fun _ => P.price z) continuousOn_const
    (b.cont.mono (fun _ hy => hy.1)) ?_ zz rfl ⟨hw,h⟩
  intro y hy
  funext X
  rw [b.charge hz,b.charge hy.1]
  exact hy.2.equal_eval _

theorem fare (h : P.Quiet (w-z)) (b : P.Bench d) (hz : z ∈ L.ctube) (hw : w ∈ L.ctube) :
    P.fare z = P.fare w := by
  have tz := tendsto_lift hz L.base_mem
  have tw := tendsto_lift hw L.base_mem
  funext X
  refine tendsto_nhds_unique_of_eventuallyEq ((b.tendsto_fare hz X).comp tz)
    ((b.tendsto_fare hw X).comp tw) ?_
  filter_upwards [tz.eventually eventually_mem_nhdsWithin,
    tw.eventually eventually_mem_nhdsWithin] with t hz hw
  simp only [Function.comp_apply]
  rw [price (by simpa) b hz hw]

theorem redeems (h : P.Quiet (w-z)) (b : P.Bench d) (hz : z ∈ L.ctube) (hw : w ∈ L.tube) :
    P.Redeems z w :=
  ⟨hw,h.fare b hz (L.tube_subset_ctube hw)⟩

theorem pull [Finite κ] {p : Route ι κ} (h : Q.Quiet (p.lin v))
    (b : P.Bench d) (c : Q.Bench e) (hp : p.Safe L M)
    {F : C → D} {r} (f : ∀ z ∈ L.tube, P.Quotes Q F z (p z) r) :
    P.Quiet v := by
  intro X
  have ne : (r:ℂ) ≠ 0 := by exact_mod_cast (f _ L.base_mem).pos.ne'
  rw [← smul_eq_zero_iff_right ne, ← map_smul, ← b.pull_χ c hp f,
    Route.pull, diff_pull, pushDir_dir,h,map_zero]

/-- The interior lifting test need only be certified once. -/
theorem admits {p : Route κ ι} {y} (h : P.Quiet v)
    (b : P.Bench d) (hp : p.Safe M L) (hy : p y + v ∈ L.tube) :
    P.Admits M p := by
  refine ⟨hp, ?_⟩
  intro z hz
  obtain ⟨k,hk,f⟩ := Pos.exists_fits hz (im y)
  let u := (k+1)⁻¹
  have cu : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨p z + u • v,
    redeems (by simpa using h.real_smul u) b
      (hp.maps_closed (M.tube_subset_ctube hz)) ?_⟩
  rw [mem_tube,map_add] at hy
  rw [mem_tube,map_add,map_smul]
  refine (hy.smul hu).mono ?_
  rw [smul_add]
  refine Le.add ?_ (L.leSelf _)
  rw [p.im_run y,p.im_run z,smul_add]
  refine Le.add (by simpa using NN.le_smul hp.zero cu) ?_
  rw [← map_smul]
  apply hp.le
  have g := (f.le.trans ((Pos.nn hz).le_smul (show k ≤ k+1 by linarith))).smul hu.le
  rw [inv_smul_smul₀ (by positivity : k+1 ≠ 0)] at g
  exact g

end Quiet

/-- Convenient criterion, testing only the vector part and a real lift. -/
theorem Nominal.admits {p : Route κ ι} {f : (ι → ℝ) →ₗ[ℝ] (ν → ℝ)}
    (h : P.Nominal f) (b : P.Bench d) (hp : p.Safe M L)
    {x y} (hy : L.Pos y) (e : f (p.vec x) = f y) :
    P.Admits M p := by
  have z : f (y-p.vec x) = 0 := by simp [e]
  refine (Quiet.ic_of_silent (h z)).admits b hp (y := ic x) ?_
  rw [mem_tube,map_add,p.im_run,im_ic,im_ic,add_assoc,add_sub_cancel]
  exact NN.add_pos hp.zero hy

theorem Nominal.admits_of_spans {p : Route κ ι} {f : (ι → ℝ) →ₗ[ℝ] (ν → ℝ)}
    (h : P.Nominal f) (b : P.Bench d) (hp : p.Safe M L)
    (spans : Function.Surjective (f.comp p.vec)) : P.Admits M p := by
  obtain ⟨x,hx⟩ := spans (f L.unit)
  exact h.admits b hp L.unit_pos hx

end Chart
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
