module
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.LeafUse

/-! # Changing the input space -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf

open Analysis.Langlands
open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k] [Points k]
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {l : U.Leaf V}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
variable (l) (g : W →L[ℂ] V)

/-- Restrict a proposal to new input data. -/
def pre : U.Leaf W where
  forms := l.forms.comp g.toLinearMap
  domain := l.domain.comap ((PSquare.map (g.restrictScalars ℝ)).toLinearMap.prodMap LinearMap.id)
  emit := l.emit.comp ((PSquare.map (g.restrictScalars ℝ)).toLinearMap.prodMap LinearMap.id)

section
omit [Lattice P]

theorem mem_pre {a} : a ∈ (l.pre g).domain ↔
    (PSquare.map (g.restrictScalars ℝ) a.1, a.2) ∈ l.domain := Iff.rfl

theorem pre_forms (w) : (l.pre g).forms w = l.forms (g w) := rfl

theorem pre_emit (a) : (l.pre g).emit a =
    l.emit (PSquare.map (g.restrictScalars ℝ) a.1, a.2) := rfl

variable {l}

theorem Unary.pre (h : l.Unary) (e : W ≃L[ℂ] V) :
    (l.pre e.toContinuousLinearMap).Unary where
  bijective := h.bijective.comp e.bijective
  small x := by
    refine (h.small (fun i => e (x i))).trans ?_
    rw [e.toHomeomorph.isInducing.tendsto_nhds_iff (f := x)]
    change _ ↔ Filter.Tendsto _ _ (nhds (e 0))
    rw [map_zero]
    exact Iff.rfl

end

variable {l}

namespace Ready

variable (r : l.Ready X)
include r

theorem pre_tensor (t) : (l.pre g).tensor t =
    l.tensor (PSquare.map (g.restrictScalars ℝ) t) :=
  r.patterns.pattern_pre (g.restrictScalars ℝ) t

theorem pre_label (a) : (l.pre g).label a =
    l.label (PSquare.map (g.restrictScalars ℝ) a.1, a.2) :=
  Prod.ext (r.pre_tensor g a.1) rfl

theorem pre : (l.pre g).Ready X where
  patterns := r.patterns.pre (g.restrictScalars ℝ)
  reaches := r.reaches
  localLift _ _ := by rw [r.pre_tensor]; exact r.localLift ..
  presented ha := by rw [r.pre_tensor]; exact r.presented ((l.mem_pre g).mp ha)

end Ready

variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
  {U' : Setup D' P'} {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'}
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {l' : U'.Leaf V'} {c : U.Compare U' F φ} {f : V →L[ℝ] V'}
variable {W' : Type} [NormedAddCommGroup W'] [NormedSpace ℂ W']

theorem Transports.pre (h : l.Transports l' c f) (g' : W' →L[ℂ] V')
    (b : W →L[ℝ] W') (hbg : ∀ w, f (g w) = g' (b w)) :
    (l.pre g).Transports (l'.pre g') c b := by
  have ht t : PSquare.map (g'.restrictScalars ℝ) (PSquare.map b t) =
      PSquare.map f (PSquare.map (g.restrictScalars ℝ) t) := by
    rw [← ContinuousLinearMap.comp_apply, ← PSquare.map_comp,
        ← ContinuousLinearMap.comp_apply (PSquare.map f), ← PSquare.map_comp]
    exact congrArg (fun z => PSquare.map z t) (ContinuousLinearMap.ext fun w => (hbg w).symm)
  exact {
    forms w := (h.forms (g w)).trans (congrArg _ (hbg w))
    domain ha := by
      simp only [mem_pre, ht]
      exact h.domain ((l.mem_pre g).mp ha)
    emit ha := by
      simp only [pre_emit, ht]
      exact h.emit ((l.mem_pre g).mp ha)
  }

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
