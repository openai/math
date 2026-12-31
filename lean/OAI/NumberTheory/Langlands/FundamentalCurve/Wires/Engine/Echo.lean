module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.ToSt

/-!
# Seen vectors, including translated orbits
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine

@[expose] public section

open Shadow ED Forms ArithmeticIntersections
open scoped InnerProductSpace

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} {R : Arith}
variable [Division] [Algebra K0 k] [Points k] [Points.FramesAPI k] [KAction W.scalar]
variable {P : Pool W.Live} {M : Model k P}
variable {X : W.C} {B : CommAlgCat.{0} k}

variable (e : W.Engine R) (s : Scalar R)

/-- A presentation yielding this specific vector and value. -/
def Sees (v : s.H) (ρ : B →ₐ[k] W.End X) (p : Phi B) : Prop :=
  ∃ (d : Type) (_ : Fintype d) (D : Diagram d R.B)
      (t : Framed k d B) (x : d → GaussRat),
    e.Read s D t ρ ∧ v = s.vec D (GaussRat.toComplex ∘ x) ∧ p = t.phi x

variable {e s}
variable {v : s.H} {ρ : B →ₐ[k] W.End X} {p : Phi B}
variable {F : W.Frame M} {m : Meter k M.R}

theorem Read.sees {d} [Fintype d] {D t} (h : e.Read s D t ρ) (x : d → GaussRat) :
    e.Sees s (s.vec D (GaussRat.toComplex ∘ x)) ρ (t.phi x) :=
  ⟨_,_,_,_,_,h,rfl,rfl⟩

theorem Sees.rat (h : e.Sees s v ρ p) : (W.meter X).Rational ρ := by
  obtain ⟨_,_,_,_,_,a,-⟩ := h
  exact a.rat

theorem Sees.pos (h : e.Sees s v ρ p) : 0 < W.size X := by
  obtain ⟨_,_,_,_,_,a,-⟩ := h
  exact a.pos

theorem Sees.visible (h : e.Sees s v ρ p) : e.Visible s v := by
  obtain ⟨_,_,_,_,_,a,rfl,-⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,a,rfl⟩

theorem Sees.toSt (h : e.Sees s v ρ p) (he : e.HasToSt s F m) :
    e.toSt s F m v = F.vWire m X ρ p := by
  obtain ⟨_,_,_,_,_,a,rfl,rfl⟩ := h
  exact he.read a _

variable (e s) (V : Submodule ℂ s.H) (orbit : V → G.Z → s.H)

/-- An echoed vector, with strict coefficients also reading its whole orbit. -/
structure Echo (v : V) (ρ : B →ₐ[k] W.End X) (p : Phi B) : Prop where
  sees : e.Sees s v ρ p
  strict (b) : W.Strict (KEnd.hom (ρ b))
  tr (z : G.Z) : ∃ σ : B →ₐ[k] W.End X,
    (∀ b, W.tr z (KEnd.hom (ρ b)) = KEnd.hom (σ b)) ∧
    e.Sees s (orbit v z) σ p

/-- Efficient approximation of arbitrary vectors by echoed vectors. -/
def Echoes : Prop :=
  ∀ (v : V) {ε : ℝ}, 0 < ε → ∃ (w : V) (X : W.C) (B : CommAlgCat.{0} k)
      (ρ : B →ₐ[k] W.End X) (p : Phi B),
    e.Echo s V orbit w ρ p ∧ dist v w < ε ∧
    (W.meter X).q ρ p + ‖v‖^2 - 2*(⟪v,w⟫_ℂ).re < ε

variable {e s V orbit}

theorem Echoes.dense (h : e.Echoes s V orbit) :
    Dense {v | ∃ (X : W.C) (B : CommAlgCat.{0} k)
      (ρ : B →ₐ[k] W.End X) (p : Phi B), e.Echo s V orbit v ρ p} := by
  rw [Metric.dense_iff]
  intro v _ hε
  obtain ⟨w,_,_,_,_,hw,hvw,-⟩ := h v hε
  exact ⟨w, (Metric.mem_ball'.2 hvw), _,_,_,_,hw⟩

theorem Echoes.le_visible (h : e.Echoes s V orbit) :
    V ≤ e.visible s := by
  suffices ∀ v : V, (v : s.H) ∈ e.visible s from fun _ hv => this ⟨_,hv⟩
  intro v
  have hc : IsClosed {w : V | (w : s.H) ∈ e.visible s} :=
    (Submodule.isClosed_topologicalClosure _).preimage continuous_subtype_val
  exact closure_minimal (by rintro _ ⟨_,_,_,_,hw⟩; exact visible_mem e s hw.sees.visible)
    hc (h.dense v)

theorem Echoes.norm_eq (h : e.Echoes s V orbit) (he : e.HasToSt s F m)
    (w : V) : ‖e.toSt s F m (w : s.H)‖ = ‖w‖ :=
  he.norm_eq _ (h.le_visible w.mem)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine
