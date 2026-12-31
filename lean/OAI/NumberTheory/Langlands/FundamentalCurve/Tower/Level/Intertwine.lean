module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.StablePull

/-!
# Intertwining pull on stable vectors
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED Forms

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable [SecondCountableTopology T.K] (L : T.Level)
variable [L.CoreScores] [L.HasToSt] [L.score.HasStPull]

public theorem stPull_toSt (z : L.Z) (v : L.height) :
    L.score.stPull z (L.toSt v) = L.toSt (L.hPull z v) := by
  have hc : IsClosed {v : L.height |
      L.score.stPull z (L.toSt v) = L.toSt (L.hPull z v)} :=
    isClosed_eq ((L.score.stPull z).continuous.comp L.toSt.continuous)
      (L.toSt.continuous.comp
        ((continuous_const (y := (Real.sqrt z.scale : ℂ))).smul (L.heightRep.ρ z⁻¹).continuous))
  refine closure_minimal ?_ hc (L.dense_echo v)
  rintro w ⟨X,C,ρ,p,h⟩
  obtain ⟨σ,k,h'⟩ := h.tr z
  have e : L.wires.translate z ρ h.sees.rat = σ := by
    apply AlgHom.ext
    intro x
    exact KEnd.hom.injective ((L.wires.hom_translate z h.sees.rat x).trans (k x))
  change L.score.stPull z (L.toSt w) = L.toSt (L.hPull z w)
  rw [L.sees_toSt h.sees,L.sees_toSt h']
  have : Scores.HasStPull (U := L.wires.Live) L.score :=
    (inferInstance : L.score.HasStPull)
  exact (L.frame_good.stPull_vWire h.sees.pos z h.sees.rat _).trans
    (congrArg (fun a => L.frame.vWire _ X a p) e)


section changeLevel

omit [L.HasToSt] [L.score.HasStPull]

variable (M : T.Level) [M.CoreScores]

/-- A reading at L is also one at M as soon as its coefficients are rational there. -/
public theorem sees_of {X : B.R.NG} {C : CommAlgCat.{0} B.k}
    {ρ : C →ₐ[B.k] L.wires.End X} {p v}
    (h : L.engine.Sees B.heightScalar v ρ p)
    (hm : (M.wires.meter X).Rational ρ) :
    M.engine.Sees B.heightScalar v ρ p := by
  obtain ⟨_,_,D,t,x,⟨hh,_,hp,hpr⟩,hv,he⟩ := h
  exact ⟨_,_,D,t,x,⟨hh,hm,hp,hpr⟩,hv,he⟩

end changeLevel

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
