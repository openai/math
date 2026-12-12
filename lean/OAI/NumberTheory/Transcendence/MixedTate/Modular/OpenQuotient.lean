module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.IsBeta
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SmoothLayer
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KugaOps
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate

/-!
# Open projection for modular regulators

Given suitable parameters, there is a surjection of archimedean
systems, from H¹ of an open modular curve (twisted) to the twisted
modular homology, such that on regulator forms β one has an
exact L-value formula.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular
open Cell Analytic Elliptic Groups Matrix Zeta

structure OpenQuotient {O : Orbit} (p : Params O) (m : ℕ)
    (S : CurveModel p.M) {J : Type} [Fintype J] [DecidableEq J]
    (r : (single S.Y).Frames (algebraMap ℚ ℂ) 1 J) where
  V : RSys ⊥ HT O.Ax
  W : PureWitness O m V
  mu : W.MuModel
  W' : PureWitness O m V
  point : W'.PointModel
  reindex : Params.Reindex W W'
  pi : Matrix O.Ax J ℂ
  hom : ((r.arch ⊥).tateTwist (archTate _) (m+2)).IsHom V pi
  surj : Function.Surjective pi.mulVec
  proj : Hs S.Y 1 →ₗ[ℂ] (O.Ax → ℂ)
  proj_B (v) : proj (r.B v) = pi *ᵥ v
  diamond (y) : proj (sp (S.diamondY p.D) y) = proj y
  hit [DrCmp] (q : ℚ) (hq : q ≠ 0) :
    ∃ x, W'.MinusGenerator x ∧
      ∀ β : (ZMod p.M)ˣ → Form (S.Y.pt Qc),
        (∀ i, (β i).HasDeg 1) → (∀ i, Form.d (β i) = 0) →
        (∀ i, p.IsBeta m S i (β i)) →
        ∀ u, u - O.c.val *ᵥ u =
          (q * (tau^(m+2) * tau^(m+2))⁻¹) • ∑ i, p.α i • proj (formH 1 (β i)) →
        W'.ExactFormula x u

lemma OpenQuotient.proj_surj {O : Orbit} {p : Params O} {m : ℕ}
    {S : CurveModel p.M} {J : Type} [Fintype J] [DecidableEq J]
    {r : (single S.Y).Frames (algebraMap ℚ ℂ) 1 J} (Q : OpenQuotient p m S r) :
    Function.Surjective Q.proj := by
  intro x
  obtain ⟨v,rfl⟩ := Q.surj x
  exact ⟨_,Q.proj_B v⟩

class OpenProjection : Prop where
  exists_openQuotient (O : Orbit) (m : ℕ) :
    ∃ p : Params O, ∀ (S : CurveModel p.M) (J : Type) [Fintype J] [DecidableEq J]
      (r : (single S.Y).Frames (algebraMap ℚ ℂ) 1 J),
      Nonempty (OpenQuotient p m S r)

end OAI.NumberTheory.Transcendence.MixedTate.Modular
