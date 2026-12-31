module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Rail
import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.SingleTheory
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-! Add chart tracks to a pool carrier. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Forms CategoryTheory Filter Topology
open scoped RealInnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal
open Shadow Pairing Axes

variable {k : Type} [Field k] [Points k] {K : Kit k} {n : ℕ}
  {X : Axes K n} {C : X.Colors} {m : Metering K}

namespace Rail

variable (r : Rail C m)

include r in
theorem merge {R S : CommAlgCat.{0} k} {ρ : R →ₐ[k] X.d.R} {σ : S →ₐ[k] X.d.R}
    (hr : X.meter.Rational ρ) (hs : X.meter.Rational σ) :
    ∃ (T : CommAlgCat.{0} k) (τ : T →ₐ[k] X.d.R) (f : R ⟶ T) (g : S ⟶ T) (l u : X.P.Move),
      X.meter.Rational τ ∧ Full τ ∧
      (∀ x, τ (f x) = X.d.move l (ρ x)) ∧
      (∀ y, τ (g y) = X.d.move u (σ y)) := by
  let B := K.g.stage (K.ord n).c
  obtain ⟨p, q, d⟩ := B.disjoint_columns
  let l := X.relabel (B.rowMove p)
  let u := X.relabel (B.rowMove q)
  let α := (X.d.move l).comp ρ
  let β := (X.d.move u).comp σ
  have comm x y : Commute (α x) (β y) := by
    obtain ⟨I, hI⟩ := X.d.cover (ρ x)
    obtain ⟨J, hJ⟩ := X.d.cover (σ y)
    refine X.d.commute (X.d.move_mem l hI) (X.d.move_mem u hJ) (Finset.disjoint_left.mpr ?_)
    intro i hi hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j, _, e⟩ := Finset.mem_map.mp hj
    exact d i j e.symm
  have := r.law.play
  have := r.law.regular
  have ha : X.meter.Rational α := fun x => (X.s.pres_move l).rat_iff.mpr (hr x)
  have hb : X.meter.Rational β := fun y => (X.s.pres_move u).rat_iff.mpr (hs y)
  obtain ⟨T, τ, j, hj, ht⟩ := enlarge (ha.joint (X.s.rat_add) hb comm)
  let f := Meter.left R S ≫ j
  let g := Meter.right R S ≫ j
  have hf x : τ (f x) = X.d.move l (ρ x) := (hj.agrees _).trans (Meter.joint_left ..)
  have hg y : τ (g y) = X.d.move u (σ y) := (hj.agrees _).trans (Meter.joint_right ..)
  exact ⟨T, τ, f, g, l, u, ht, hj.toFull, hf, hg⟩

theorem actor {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] X.d.R}
    (many : Trop.ManyUnits k R) (hr : X.meter.Rational ρ) :
    ∃ (b : X.Actor) (f : R ⟶ b.R), (r.disk ρ).Moves (r.disk b.act) f := by
  have := r.law.regular
  obtain ⟨T, τ, f, g, l, u, ht, full, hf, hg⟩ := r.merge hr (σ := X.chart) r.law.chart_rat
  have tracks i : ∃ z, X.Tracks τ i z := by
    let t := ((K.ord n).c.coord i).toOne
    obtain ⟨w⟩ := (K.g.subst t).nonempty_record
    refine ⟨CommAlgCat.ofHom (K.g.map w) ≫ g, u * X.relabel ((K.g.subst t).wireMove w),
      fun x => ?_⟩
    rw [X.d.move_mul, ← r.law.chart_map r.marks.toValid i w]
    exact hg _
  exact ⟨⟨T, τ, ht, full.many ht, tracks⟩, f, r.moves many hr ht f l hf⟩

theorem is_anchor [Points.HeightAPI k] (im : m.Imprints)
    (b : X.Actor) (a : X.Anchor m b.act) :
    (r.disk b.act).j = a.j.toContinuousLinearMap := by
  have single (i) (x : K.H) :
      (r.disk b.act).j (Legs.single ℝ i x) = a.j (Legs.single ℝ i x) := by
    obtain ⟨f, hf⟩ := b.tracks i
    obtain ⟨q, tq⟩ := im x
    refine tendsto_nhds_unique ?_ (a.tendsto hf tq)
    obtain ⟨hu, p, e⟩ := Axes.includes r.marks.toValid hf
    refine (r.approach b.good b.rat i hu f p e x q ?_).2
    have t := (tendsto_iff_dist_tendsto_zero.mp tq).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at t
    exact t.congr (fun _ => r.marks.inner_scheme ..)
  ext x
  rw [← Legs.sum_single ℝ x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => single i _

end Rail
end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
