module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Rail
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Plane
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Pack
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Venue
public import OAI.NumberTheory.Langlands.FundamentalCurve.MeterSub
import OAI.NumberTheory.Langlands.FundamentalCurve.Pool
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.WireProof

/-! Comparing pool carriers and wire carriers via word placement. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Forms _root_.CategoryTheory Filter Topology
open scoped RealInnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal

namespace Rail

open Scope Shadow
open scoped Ac
variable {C : Ac.{0}} [Tensor C] {S : Scope C} {n : ℕ}
  {k : Type} [Field k] [Points k]
open Pairing
variable {T : Scope C} {U : Studio T k} {V : U.Venue S n} {v : V.Valid}
  {a : v.hall.Action} {m : Metering U.K} (r : Rail (v.colors a) m)

abbrev plane : Plane S k n U.K.H where
  D := V.D
  r := V.r
  laws := v.family.all.laws
  beam i := (v.family.fit i).laws
  I := r.I

/-- Put a wire into the pool. -/
abbrev put (w : r.plane.D.pool.Word) : r.plane.W.End w.obj →ₐ[k] a.axes.d.R :=
  letI := v.family.all.laws
  show r.plane.W.End w.obj →ₐ[k] _ from
    v.family.all.good.toSound.place w

theorem emb (w) :
    (r.plane.W.meter _).Embeds a.axes.meter (r.put w) := by
  have := v.family.all.laws
  have := v.family.all.play
  exact v.family.all.good.place_embeds w

variable (p : r.plane.Valid)

include p

theorem here (w) (b : Cell r.plane.W w.obj) :
    let σ := (r.put w).comp b.act
    a.axes.meter.Rational σ ∧
    r.plane.disk b = r.disk σ := by
  let σ := (r.put w).comp b.act
  have many := b.many p.priced
  have hs : a.axes.meter.Rational σ := fun x => (r.emb w).rat.mpr (b.rat x)
  refine ⟨hs, ?_⟩
  have price : (fun i => fee ((r.plane.W' i).meter _) b.act) =
      fun i => fee ((v.colors a).meter i) σ := by
    funext i
    have := (v.family.fit i).play
    have := (v.family.fit i).laws
    have e : ((r.plane.W' i).meter _).Embeds ((v.colors a).meter i) (r.put w) :=
      (v.family.fit i).good.place_embeds w
    symm
    ext d
    simpa using same_fee (p.color i _ b.pos) (r.price i) many (r.plane.rat b i) (r.color hs i)
      (𝟙 _) (fun x => e.height (r.plane.rat b i x)) d
  change r.plane.disk b = r.disk σ
  unfold Plane.disk disk
  rw [r.total many hs, price]
  congr 1
  funext i
  ext x
  exact ((p.stable i).place (v.family.fit i).good.toSound w (r.plane.rat b i) x).symm

theorem wire {R : CommAlgCat.{0} k} {μ : R →ₐ[k] a.axes.d.R} (hu : a.axes.meter.Rational μ)
    {J} (hJ : ∀ x, μ x ∈ a.axes.d.onWord J) :
    ∃ (w : r.plane.D.pool.Word) (b : Cell r.plane.W w.obj) (f : R ⟶ b.R),
      ∀ x, r.put w (b.act (f x)) = μ x := by
  obtain ⟨w, rfl⟩ := r.plane.D.pool.exists_word J
  have : ∃ σ, (r.put w).comp σ = μ := by
    have := v.family.all.laws
    exact v.family.all.good.toSound.lift_word w μ hJ
  obtain ⟨σ, rfl⟩ := this
  have hs : (r.plane.W.meter _).Rational σ := fun x => (r.emb w).rat.mp (hu x)
  obtain ⟨b, f, e⟩ := cell _ p.priced (Wires.word_pos (W := r.plane.W) w) hs
  exact ⟨w, b, f, fun x => congrArg (r.put w) (e.agrees x)⟩

variable [Points.HeightAPI k] [Points.AccessAPI k]
open TopologicalSpace

theorem system [SeparableSpace U.K.H] (hn : 0 < n)
    (mv : m.Moves) (im : m.Imprints) :
    System r.plane.disks := by
  let x := denseSeq U.K.H
  obtain ⟨R, μ, st, ⟨J, hJ⟩, ap⟩ := pack r.marks mv im x
  have hu : U.K.meter.Rational μ := fun y => (st y).rat
  apply p.system hn
  intro i
  have hx : a.axes.meter.Rational (r.law.axisAct i μ hu) := fun _ => r.law.axis_rat i (hu _)
  obtain ⟨w, b, f, e⟩ := r.wire p hx (fun y => r.law.axis_supp i (hu y) (hJ y))
  obtain ⟨hs, ed⟩ := r.here p w b
  refine ⟨⟨_, b⟩, fun z => ?_⟩
  change ‖(r.plane.disk b).j _‖ = _
  rw [ed]
  refine (denseRange_denseSeq U.K.H).induction_on z (isClosed_eq (by fun_prop) continuous_norm) ?_
  intro j
  obtain ⟨q, t⟩ := ap j
  exact (r.approach (b.many p.priced) hs i hu f 1
    (fun y => (e y).trans (a.axes.d.move_one _).symm) (x j) q t).1

end Rail
end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
