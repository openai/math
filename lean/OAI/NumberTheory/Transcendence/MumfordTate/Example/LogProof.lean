module

import OAI.NumberTheory.Transcendence.MumfordTate.Example.Extension
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Independence
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.LogDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Frames
public import OAI.NumberTheory.Transcendence.MumfordTate.K.Hypotheses
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Gm
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Graded
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Proof23

/-!
# Concluding the example with log 2 and log 3
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

open Groups AlgebraicGeometry Cell
variable [DlogTheory]

lemma Choice.relative_F_one {k ι : Type} [Field k] [DecidableEq ι] [Fintype ι]
    {s : k →+* ℂ} {marks : ι → kˣ} (L : Choice s marks) :
    (cell marks).FD 1 1 = Submodule.span k {dlogRel marks} := by
  obtain ⟨r,hw,hr⟩ := L.exists_frames
  have he := (extension_shape L.logs).F_one_dual
  rw [← hr] at he
  have h : r.FD 1 = Submodule.span k {Pi.single none 1} := by
    apply vecSpan_injective s
    rw [vecSpan_span_singleton, vecMap_single, map_one, ← r.hsys_FdR]
    exact he
  let f := r.d.equivFun.symm.toLinearMap
  have h' : Submodule.map f (r.FD 1) = (cell marks).FD 1 1 :=
    Submodule.map_comap_eq_of_surjective r.d.equivFun.symm.surjective _
  rw [← h',h, Submodule.map_span, Set.image_singleton]
  simp [f,hw.dlog]

theorem logExample [RSys.GradeTheory.{0}] [RSys.IntersectionTheory.{0}]
    [Gm.PeriodDlog] (h : HGeometric.HCategory) : LogExample := by
  obtain ⟨r,hw,hr⟩ := choice23.exists_frames
  change r.hsys.dual = system logs23 at hr
  have geom : HGeometric (system logs23) := by
    rw [← hr]
    exact h.dual (r.hsys_geometric .rat)
  have ai := independent logs23 logs23_linear (h.comparison geom)
  have mt := mt_eq logs23 logs23_linear
  exact {
    geometry := geometry23
    realization := ⟨r, hw, hr, congrArg RSys.P hr⟩
    dlog_generator := ⟨Gm.dlogD_ne_zero (algebraMap ℚ ℂ), Gm.span_dlogD (algebraMap ℚ ℂ)⟩
    relative_F_one := choice23.relative_F_one
    geometric := geom
    extension := extension_shape logs23
    associated_grade := isGrade logs23
    mt := mt
    dim_mt := by rw [mt,zdim_group]; simp
    independent := ai
    fields := field_result_of_category logs23 h geom ai
  }

end OAI.NumberTheory.Transcendence.MumfordTate.Example
