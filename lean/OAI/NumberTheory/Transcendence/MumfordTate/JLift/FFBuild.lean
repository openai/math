module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFModel
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PMTSpec
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFDescend
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFFixed

/-! # Annulus ingredients: bundle interface and constants -/

namespace OAI.NumberTheory.Transcendence

open FF.Construction

public theorem FF.Models.assemblyStep : FF.Models := by
  intro p _
  obtain ⟨M⟩ := Frame.nonempty p
  exact ⟨{
    A := M.A
    L := M.L
    lo := M.lo
    hi := M.hi
    lo_injective := M.lo_injective
    hi_injective := M.hi_injective
    norm_A := M.norm_A
    continuous_lo := M.continuous_lo
    continuous_hi := M.continuous_hi
    pivot := M.pivot
    pivot_zero := M.pivot_zero
    pivot_one := M.pivot_one
    pivot_mul := M.pivot_mul
    pivot_p := M.pivot_p
    pivot_lo_le_hi := M.pivot_lo_le_hi
    unit_iff := M.unit_iff
    lo_act := M.lo_act
    hi_act := M.hi_act
    eval := M.eval
    eval_injective := M.eval_injective
    eval_act := M.eval_act
    proj_continuous := M.proj_continuous
    surjective_res := M.surjective_res
    t := M.t (FF.eps p)
    eval_t := M.eval_t _
    hi_t := M.hi_t _
    dvd_iff_res := M.dvd_iff_res _
    scalar := M.scalar
    eval_scalar := M.eval_scalar
    norm_scalar := M.norm_scalar
    hi_scalar := M.hi_scalar
    constant := M.constant
    descend := M.descend
    solve_unit := M.solve_unit
    solve_add := M.solve_add_of_width (M.t_ne (FF.eps p)) (M.width_t _)
    F := Flat p
    norm_rat := Flat.norm_rat
    exists_norm := Flat.exists_norm p
    r := M.R.r
    r_pos := M.R.pos
    r_irr := M.R.irr
    teich := M.teich
    norm_teich := M.norm_lo_teich
    hi_teich := M.hi_teich
    norm_pivot := M.has_pivot
    approx := M.approx_closed
    carry := M.carry_closed }⟩

public theorem Deep.BCFixed.assemblyStep : Deep.BCFixed := by
  intro p _
  obtain ⟨M⟩ := Frame.nonempty p
  exact M.bc_fixed

end OAI.NumberTheory.Transcendence
