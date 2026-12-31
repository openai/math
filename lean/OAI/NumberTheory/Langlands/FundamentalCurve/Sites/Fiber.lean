module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Flat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Intertwiner
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Metric
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Stabilizer

/-!
# Equivalence with representations of stabilizer; induction
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}
variable {S T : Type} {G H K J : Type}
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K] [Group J] [TopologicalSpace J]
variable {σ : Sheeting G S} {τ : Sheeting K T} {s : S} {t : T}
variable {i : H →ₜ* G} {k' : J →ₜ* K}
variable {ι j : Type} [Fintype ι] [Fintype j] [DecidableEq ι] [DecidableEq j]

namespace SheetRep

variable (V : SheetRep σ ι)

/-- Representation of the stabilizer at one fiber. -/
def fiber (p : IsSheetStab σ s i) : FrameRep H ι where
  toFun h := V.mat (i h) s
  continuous_toFun := (continuous_apply s).comp (V.mat.continuous.comp i.continuous)
  map_one' := by simp
  map_mul' _ _ := by simp [p.fixes]

/-- Restriction on fibers after pulling to a new group and a new sheet set.
A suitable ψ always exists by IsSheetStab.exists_factor. -/
theorem fiber_change (φ : K →ₜ* G) {r} (hr : SheetEquivariance τ (σ.comp φ) r)
    (p : IsSheetStab σ (r t) i) (p' : IsSheetStab τ t k')
    (ψ : J →ₜ* H) (e : ∀ x, φ (k' x) = i (ψ x)) :
    ((V.pull φ).reindex hr).fiber p' = (V.fiber p).comp ψ :=
  DFunLike.ext _ _ fun x => congrArg (fun g => V.mat g (r t)) (e x)


variable (W : SheetRep σ j)

def homAction : SheetAction σ (Matrix j ι ℂ) where
  ma g s := carryMat (V.mat g s) (W.mat g s)
  one _ _ := by simp
  mul _ _ _ _ := by simp [carryMat_mul]

theorem hom_parallel (m) : (V.homAction W).Parallel m ↔ V.Intertwines W m :=
  forall_congr' fun _ => forall_congr' fun _ => eq_comm.trans (carryMat_eq ..)

theorem hom_fixed (p : IsSheetStab σ s i) (m) :
    (V.homAction W).Fixed s i m ↔ (V.fiber p).Intertwines (W.fiber p) m :=
  forall_congr' fun _ => carryMat_eq ..

/-- Full faithfulness on intertwiners by evaluation. Preserves identity and
composition by the pointwise formulas. -/
def fiberHom (tr : SheetTransitive σ) (p : IsSheetStab σ s i) :
    {m // V.Intertwines W m} ≃ {m // (V.fiber p).Intertwines (W.fiber p) m} :=
  (Equiv.subtypeEquivRight (fun m => (V.hom_parallel W m).symm)).trans
    (((V.homAction W).fiberEquiv tr p).trans (Equiv.subtypeEquivRight (V.hom_fixed W p)))

theorem fiberHom_apply (tr : SheetTransitive σ) (p : IsSheetStab σ s i) (m) :
    (V.fiberHom W tr p m).val = m.val s := rfl

def metricAction : SheetAction σ (PositiveForm ι) where
  ma g s := carryForm (V.mat g s)
  one _ _ := by simp
  mul _ _ _ _ := by simp [carryForm_mul]


def fiberMetric (tr : SheetTransitive σ) (p : IsSheetStab σ s i) :
    {m // V.Preserves m} ≃ {m // ∀ h, carryForm (V.fiber p h) m = m} :=
  let e : {m // V.Preserves m} ≃ {m // V.metricAction.Parallel m} :=
    Equiv.subtypeEquivRight fun _ => forall_congr' fun _ => forall_congr' fun _ => eq_comm
  e.trans (V.metricAction.fiberEquiv tr p)

theorem fiberMetric_apply (tr : SheetTransitive σ) (p : IsSheetStab σ s i) (m) :
    (V.fiberMetric tr p m).val = m.val s := rfl

end SheetRep

variable [IsTopologicalGroup G]

namespace CrossSection

variable (c : CrossSection σ s)

/-- Inverse construction. Via `c.back`, i.e. the usual induction cocycle. -/
def spread (p : IsSheetStab σ s i) (ρ : FrameRep H ι) : SheetRep σ ι where
  mat := ⟨fun g t => ρ (c.back p g t),
    continuous_pi fun t => ρ.continuous.comp (c.continuous_back p t)⟩
  mat_one _ := by simp
  mat_mul _ _ _ := by simp

theorem spread_intertwines (p : IsSheetStab σ s i)
    {ρ : FrameRep H ι} {ρ' : FrameRep H j} {m}
    (h : ρ.Intertwines ρ' m) :
    (c.spread p ρ).Intertwines (c.spread p ρ') (fun _ => m) := fun _ _ => h _

theorem fiber_spread (p : IsSheetStab σ s i) (ρ : FrameRep H ι) :
    (c.spread p ρ).fiber p = ρ :=
  DFunLike.ext _ _ fun h => congrArg ρ (c.back_stab p h)


theorem spread_fiber (p : IsSheetStab σ s i) (V : SheetRep σ ι) :
    (c.spread p (V.fiber p)).Gauges V (fun t => V.mat (c.rep t) s) := by
  intro g t
  have e := congrArg (fun x => V.mat x s) (c.square p g t)
  simp only [V.mat_mul, c.send, p.fixes] at e
  exact e.symm

variable [Fintype S] [DecidableEq S]

/-- Induced representation, direct sum coordinates. Thus via equivalence
`spread`, pushing forward is induction by definition. -/
def induced (p : IsSheetStab σ s i) (ρ : FrameRep H ι) : FrameRep G (S × ι) :=
  (c.spread p ρ).flat

theorem induced_apply (p : IsSheetStab σ s i) (ρ : FrameRep H ι) (g u b t a) :
    (c.induced p ρ g).val (u,b) (t,a) =
      if σ g t = u then (ρ (c.back p g t)).val b a else 0 :=
  (c.spread p ρ).flat_apply ..

end CrossSection
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
