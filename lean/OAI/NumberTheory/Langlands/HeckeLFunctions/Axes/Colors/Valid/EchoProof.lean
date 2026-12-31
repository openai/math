module

import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OAI.NumberTheory.Langlands.ColorMark
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.StableMap
import OAI.NumberTheory.Langlands.FundamentalCurve.CrossMap
import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.ColorPrice

/-!
# Constructing projection markings
-/



noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Colors.Valid
open Filter Topology CategoryTheory
open FundamentalCurve Forms Pairing

variable {k : Type} [Field k] [Points k] [Points.HeightAPI k]
  {K : Kit k} {m : Metering K} {n : ℕ} {X : Axes K n} {C : X.Colors}
  (c : C.Valid) (h : X.Law) (v : m.Valid)
include c h v

lemma lift (i : Fin n) :
    ∃ f : K.meter.St K.g.model →ₗᵢ[ℂ] (C.meter i).St X.d,
      ∀ {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] K.R} {b : X.Actor} {g : R ⟶ b.R},
        Includes b i ρ g → ∀ x,
        f (K.meter.v K.g.model ρ x) =
          (C.meter i).v X.d b.act (Phi.map g x) := by
  let := c.regular i
  let := c.carries i
  let := c.play i
  let := v.regular
  let : K.meter.Carries K.meter.height := v.total
  let := v.play
  let := K.s.hasSt
  let := (C.score i).hasSt
  have t : K.meter.Through (C.meter i) 1 (X.axis i) :=
    { nonneg := zero_le_one
      one := by simpa using h.axis_smul i 1
      mul := h.axis_mul i
      rat := fun hx => c.rat i (h.axis_rat i hx)
      bound := ⟨0, fun _ hx => by
        change |(C.score i).height _ - 1 * K.s.height _| ≤ 0
        rw [c.axis i i hx, ite_eq_left rfl, one_mul]
        rw [sub_self, abs_zero]⟩ }
  obtain ⟨f,hf,him⟩ := t.liftSt one_pos K.s.meter_compatible
    (fun ρ hr => ⟨h.axisAct i ρ hr, fun _ => rfl⟩)
    (X.relabel K.g.pool.fork.l) (X.relabel K.g.pool.fork.r)
    K.g.pool.fork.apart (fun _ => h.axis_move i _) (fun _ => h.axis_move i _)
  refine ⟨⟨f.toLinearMap, by simpa using hf⟩, ?_⟩
  rintro R ρ b g ⟨hr,a,ha⟩ x
  have rb : (C.meter i).Rational b.act := fun _ => c.rat i (b.rat _)
  have ri : (C.meter i).Rational (h.axisAct i ρ hr) := fun _ => t.rat (hr _)
  have e : b.act.comp g.hom = (X.d.move a).comp (h.axisAct i ρ hr) :=
    AlgHom.ext ha
  rw [← rb.v_comp, e, ri.v_move]
  exact him hr (fun _ => rfl) _

public theorem echo (sm : m.StableMap) : Nonempty (C.Echo m) := by
  obtain ⟨j,hj⟩ := sm
  choose f hf using c.lift h v
  let g i := (f i).toContinuousLinearMap.adjoint
  refine ⟨⟨fun b i => j.toLinearMap.toAddMonoidHom.comp
    ((g i).toAddMonoidHom.comp ((C.meter i).v X.d b.act)), ?_, ?_⟩⟩
  · intro b i p
    let := c.regular i
    let := c.carries i
    let := c.play i
    let := (C.score i).hasSt
    have rb : (C.meter i).Rational b.act := fun _ => c.rat i (b.rat _)
    change ‖j (g i _)‖ ^ 2 ≤ _
    rw [j.norm_map, c.q_fee]
    apply le_trans _ (rb.v_le X.d p)
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply ((g i).le_opNorm _).trans
    apply mul_le_of_le_one_left (norm_nonneg _)
    simpa only [g, LinearIsometryEquiv.norm_map] using (f i).norm_toContinuousLinearMap_le
  · intro b i R ρ a u x
    change j (g i _) = _
    rw [← hf i u, ← hj u.1]
    apply congrArg j
    exact DFunLike.congr_fun (f i).adjoint_comp_self _

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Colors.Valid
