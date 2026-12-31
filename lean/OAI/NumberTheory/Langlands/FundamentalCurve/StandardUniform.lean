module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Crisp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Via.Columns

/-!
# Uniform gauges from phase values
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow Via

namespace Steps

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {ι : Type} [Fintype ι] [DecidableEq ι]

def sample (x : X) : Steps X →⋆ₐ[ℂ] ℂ where
  toFun f := f.val x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

theorem gauge_ext {u v : Gauge ι (Steps X)}
    (e : ∀ x, gmap (sample x) u = gmap (sample x) v) : u = v :=
  Subtype.ext <| Matrix.ext fun i j =>
    Subtype.ext <| ContinuousMap.ext fun x => congrArg (fun a => a.val i j) (e x)

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_ext {u v : Matrix ι ι (Steps X)}
    (e : ∀ x, Matrix.map u (sample x) = Matrix.map v (sample x)) : u = v :=
  Matrix.ext fun i j =>
    Subtype.ext <| ContinuousMap.ext fun x => congrArg (fun a => a i j) (e x)

theorem unitary (u : Matrix ι ι (Steps X))
    (h : ∀ x, Matrix.map u (sample x) ∈ _root_.unitary _) :
    u ∈ _root_.unitary _ := by
  have st x : Matrix.map (star u) (sample x) = star (Matrix.map u (sample x)) :=
    Matrix.ext fun _ _ => rfl
  constructor
  · refine matrix_ext fun x => ?_
    rw [Matrix.map_mul, st, Matrix.map_one] <;> try rfl
    exact (h x).1
  · refine matrix_ext fun x => ?_
    rw [Matrix.map_mul, st, Matrix.map_one] <;> try rfl
    exact (h x).2

end Steps

namespace Shadow.Stage.Crisp

variable {k W : Type} [Field k] {P : Pool W} {M : Type} {m : M → Model k P} {B : Stage m}
  {ι : Type} [Fintype ι] [DecidableEq ι] {f : C(B.CrispSpec, Gauge ι ℂ)}

def gauge (h : B.Crisp f) : Gauge ι (Steps B.CrispSpec) :=
  let c : Matrix ι ι C(B.CrispSpec,ℂ) := fun i j => ⟨fun x => (f x).val i j, (continuous_subtype_val.comp f.continuous).matrix_elem i j⟩
  let w : Matrix ι ι (Steps B.CrispSpec) := fun i j =>
    ⟨c i j, steps (h.post fun a => a.val i j)⟩
  ⟨w, Steps.unitary w fun x => (f x).property⟩

theorem sample_gauge (h : B.Crisp f) (x) :
    gmap (Steps.sample x) h.gauge = f x := rfl

theorem entry (h : B.Crisp f) (i j) :
    B.Crisp (h.gauge.val i j).val :=
  h.post fun a => a.val i j

end Shadow.Stage.Crisp

namespace Standard.Canvas
open Shape CategoryTheory

variable {k : Type} [Field k] (C : Canvas k)
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Unitary representation on a node band. -/
abbrev Role (i : Shape) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  C.Band i →ₜ* Gauge ι ℂ

variable {C} {i j l : Shape}

abbrev reprise (ρ : C.Role j ι) (f : C.Arrow i j) : C.Role i ι :=
  ρ.comp (C.band.send f)

namespace Baton

variable (b : C.Baton)

theorem costume (ρ : C.Role j ι) (f : C.Arrow i j) (p : C.Plan f) :
    (C.stage i).Crisp
      (⟨fun x => ρ ((b.phases.val f p x)⁻¹), by fun_prop⟩ :
        C(C.Space i, Gauge ι ℂ)) :=
  (b.crisp f p).post (fun z => ρ z⁻¹)

/-- Gauge for pullback. -/
abbrev wear (ρ : C.Role j ι) (f : C.Arrow i j) (p : C.Plan f) :=
  (b.costume ρ f p).gauge

theorem wear_sample (ρ : C.Role j ι) (f : C.Arrow i j) (p : C.Plan f) (x) :
    gmap (Steps.sample x) (b.wear ρ f p) = ρ ((b.phases.val f p x)⁻¹) := rfl

theorem wear_comp (ρ : C.Role l ι) {f : C.Arrow i j} {g : C.Arrow j l} {h}
    (e : f ≫ g = h) (p q) :
    b.wear ρ h (C.system.composePlan e p q) = b.wear (reprise ρ g) f p *
      gmap (Steps.map (C.image f p)) (b.wear ρ g q) := by
  subst h
  refine Steps.gauge_ext fun x => ?_
  rw [map_mul, wear_sample, b.phases.compose f g, mul_inv_rev, map_mul, ← map_inv]
  rfl

theorem wear_one (ρ : C.Role j ι) {f : C.Arrow i j} {p : C.Plan f}
    (h : b.phases.val f p = 1) : b.wear ρ f p = 1 := by
  refine Steps.gauge_ext fun x => ?_
  rw [wear_sample, map_one,h,ContinuousMap.one_apply, inv_one, map_one]

theorem wear_const (ρ : C.Role j ι) {f : C.Arrow i j} {p : C.Plan f} {z}
    (h : b.phases.val f p = ContinuousMap.const _ z) :
    (b.wear ρ f p).val = (ρ z⁻¹).val.map (algebraMap ℂ _) :=
  Steps.matrix_ext fun x => by
    have e := b.wear_sample ρ f p x
    rw [h] at e
    exact congrArg Subtype.val e

end Baton
end Standard.Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve
