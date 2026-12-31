module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Rail.Station
import OAI.NumberTheory.Langlands.FundamentalCurve.Pool
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.WireProof
import OAI.NumberTheory.Langlands.FundamentalCurve.CrossMap

/-! Climb from the color infrastructure to carrier computations. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Forms Shadow Pairing Axes
open scoped Ac
attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] {n : ℕ}

section

open _root_.CategoryTheory

variable [Points k] [Points.HeightAPI k]
  {K : Kit k} {m : Metering K} {X : Axes K n} {C : X.Colors}

public theorem start (c : C.Valid) (h : X.Law) (v : m.Valid)
    (u : K.meter.St K.g.model ≃ₗᵢ[ℂ] K.H)
    (fit : ∀ {R : CommAlgCat.{0} k} (μ : R →ₐ[k] K.R) x,
      m.vmap μ x = u (K.meter.v K.g.model μ x)) :
    Nonempty (Rail C m) := by
  have st (i) : (C.meter i).HasSt X.d := by
    have := c.regular i
    have := c.carries i
    have := c.play i
    exact (C.score i).hasSt
  suffices e : ∀ i, ∃ I : K.H →ₗᵢ[ℝ] (C.meter i).St X.d,
      ∀ {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] K.R} (hr : K.meter.Rational ρ) (x),
        (C.meter i).v X.d (h.axisAct i ρ hr) x = I (m.vmap ρ x) by
    choose I hi using e
    exact ⟨⟨h, c, v, st, I, hi⟩⟩
  intro i
  -- As in EchoProof, lift the axis.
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
  obtain ⟨f, hf, him⟩ := t.liftSt one_pos K.s.meter_compatible
    (fun ρ hr => ⟨h.axisAct i ρ hr, fun _ => rfl⟩)
    (X.relabel K.g.pool.fork.l) (X.relabel K.g.pool.fork.r)
    K.g.pool.fork.apart (fun _ => h.axis_move i _) (fun _ => h.axis_move i _)
  let g : _ →ₗᵢ[ℂ] _ := ⟨f.toLinearMap, by simpa using hf⟩
  let G := g.comp u.symm.toLinearIsometry
  refine ⟨⟨G.toLinearMap.restrictScalars ℝ, G.norm_map⟩, fun hr x => ?_⟩
  change _ = f (u.symm (m.vmap _ _))
  rw [fit, u.symm_apply_apply]
  exact (him hr (fun _ => rfl) _).symm

end

section

variable {G : Ground} {A : Arena G}
  {W : Wires A k} {P : Pool W.Live} {d : Model k P}
  {F : W.Frame d} {s : Scores A d.R} [W.Laws]

public theorem wires (g : F.Good s) (p : s.Play d) (t : (s.meter k).Priced) : Priced W := by
  intro X hx
  have := t.regular
  have := t.carries
  have := g.regular_wire hx
  obtain ⟨i, hi⟩ := P.wire_onto ⟨X, hx⟩
  have e := g.place_embeds (P.single _ _ hi)
  exact ⟨inferInstance, e.carries fun _ => e.height⟩

theorem wstable [Points k] [Points.HeightAPI k] [Points.AccessAPI k]
    (g : F.Good s) (p : s.Play d) (t : (s.meter k).Priced) :
    F.WireStable (s.meter k) := by
  have := t.regular
  have := t.carries
  exact g.wireStable (fun X h => (wires g p t X h).regular) (fun X h => (wires g p t X h).carries)

end

open Scope

public theorem Rail.validPlane [Points k] [Points.HeightAPI k] [Points.AccessAPI k]
    {C : Ac.{0}} [Tensor C] {S T : Scope C}
    {U : Studio T k} {V : U.Venue S n} {v : V.Valid} {a : v.hall.Action}
    {m : Metering U.K} (r : Rail (v.colors a) m) :
    r.plane.Valid where
  priced := by
    have := v.family.all.laws
    exact wires v.family.all.good v.family.all.play r.priced
  color i := by
    have := (v.family.fit i).laws
    exact wires (v.family.fit i).good (v.family.fit i).play (r.price i)
  stable i := by
    have := (v.family.fit i).laws
    exact wstable (v.family.fit i).good (v.family.fit i).play (r.price i)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
