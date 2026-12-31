module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Sill
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Rail.Station
import OAI.NumberTheory.Langlands.FundamentalCurve.Pool
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.WireProof

/-! Unary operators act on each axis; compatibility of the embedding
of stable vectors. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Forms Shadow Pairing _root_.CategoryTheory
open scoped Ac

variable {k : Type} [Field k] [Points k] {n : ℕ}
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {M : Mosaic T n} {C : Fan.Chart T n} {D : Dock T k}

abbrev Aim (D : Dock T k) := D.U.K.meter.St D.U.m ≃ₗᵢ[ℂ] D.U.K.H

set_option backward.isDefEq.respectTransparency.types false in
/-- Wire and stable vector compatibility on placement from unary system. -/
structure Door [D.U.W.Laws] (d : D.Valid) (u : Aim D)
    (M : Mosaic T n) (P : Plane M.S k n D.U.K.H) : Prop where
  unary : D.U.F.WireStable D.U.K.meter
  positive {X} : 0 < D.U.W.size X → 0 < P.W.size X
  move (i : Fin n) {R : CommAlgCat.{0} k} {X}
    {ρ : R →ₐ[k] D.U.W.End X} (_h : 0 < D.U.W.size X)
    (hr : (D.U.W.meter X).Rational ρ) :
    ∃ σ : R →ₐ[k] P.W.End X, (P.W.meter X).Rational σ ∧
      (∀ x, M.graph (KEnd.hom (σ x)) = T.axis i
        ⟨B.R.view.graph (KEnd.hom (ρ x)), d.horizontal (hr x)⟩) ∧
      (∀ x, (P.F i).vWire (P.m i) X σ x = P.I i (u (D.U.F.vWire D.U.K.meter X ρ x))) ∧
      (∀ j, j ≠ i → ∀ x, (P.F j).vWire (P.m j) X σ x = 0)

theorem Rail.door [Points.HeightAPI k] [D.U.W.Laws]
    {v : (D.venue M C).Valid} {a : v.hall.Action}
    {m : Metering D.U.K} (r : Rail (v.colors a) m) (t : a.Law)
    (p : r.plane.Valid) (d : D.Valid) (u : Aim D)
    (s : D.U.F.WireStable D.U.K.meter)
    (fit : ∀ {R : CommAlgCat.{0} k} (μ : R →ₐ[k] D.U.m.R) x,
      m.vmap μ x = u (D.U.K.meter.v D.U.m μ x)) :
    Door d u M r.plane where
  unary := s
  positive := (v.hall.live _).mp
  move i {R X ρ} h hr := by
    obtain ⟨b, hb⟩ := D.U.pool.wire_onto ⟨X, h⟩
    let w := D.U.pool.single _ _ hb
    let e := d.studio.good.toSound
    let μ := (e.place w).comp ρ
    have hm : D.U.K.meter.Rational μ := fun _ => (d.studio.good.pres w).rat_iff.mpr (hr _)
    have vx y : m.vmap μ y = u (D.U.F.vWire D.U.K.meter X ρ y) :=
      (fit μ y).trans (congrArg u (s.place e w hr y))
    let z : r.plane.D.pool.Word := v.hall.relabel w
    obtain ⟨σ, k⟩ : ∃ σ, (r.put z).comp σ = r.law.axisAct i μ hm := by
      have := v.family.all.laws
      exact v.family.all.good.toSound.lift_word z _ (fun x =>
        r.law.axis_supp i (hm x) (e.place_mem w (ρ x)))
    have kx (x) : r.put z (σ x) = a.axis i (μ x) := DFunLike.congr_fun k x
    have hs : (r.plane.W.meter z.obj).Rational σ := by
      intro x
      apply (r.emb z).rat.mp
      rw [kx]
      exact r.law.axis_rat i (hm x)
    have kv j x : (r.plane.F j).vWire (r.plane.m j) X σ x =
        ((v.colors a).meter j).v a.axes.d (r.law.axisAct i μ hm) x := by
      rw [← k]
      exact ((p.stable j).place (v.family.fit j).good.toSound z
        (fun y => (r.plane.rat_iff _).mp (hs y) j) x).symm
    refine ⟨σ, hs, fun x => ?_, fun x => ?_, fun j n x => ?_⟩
    · obtain ⟨g, l, o⟩ := axis i d (hr x) M C
      refine Eq.trans (congrArg M.graph ?_) o
      exact v.family.all.good.inj z
        ((kx x).trans (link d.studio t i w _ (hr x) g l))
    · exact (kv i x).trans ((r.active i hm x).trans (congrArg (r.I i) (vx x)))
    · exact (kv j x).trans (r.inactive i j n hm x)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
