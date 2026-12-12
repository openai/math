module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Betti
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Continue
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.OpMatrix

/-!
# Marked actions: inputs for stability

Single-fiber differential positivity (`ActionPolar`) and stability
in families (`ActionFamily`, which will also use that positivity).
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder
open AlgebraicGeometry CategoryTheory Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti AGp Groups Exponential Siegel Theta

section

variable [ExpTheory] {A : AGp (Sp qbar)} {n : Type} [Fintype n] [DecidableEq n]

def Op.h1 (g : Op) (av : A.AbVar) (m : A.Mark qc n) : GL n ℂ :=
  g.gl (SP.av av) (m.bettiAlg av ℂ)

def Op.homology (g : Op) (av : A.AbVar) (m : A.Mark qc n) : GL n ℂ :=
  glDual (g.h1 av m)

/-- A polarization from each projective embedding. It suffices that
`P * J` is positive definite: no alternation needed in input. -/
structure Polar (av : A.AbVar) (m : A.Mark qc n)
    {ι : Type} [Finite ι] (e : A.alg ⟶ PSpace.rel ι _)
    (P : Matrix n n ℂ) : Prop where
  rational : ∃ Q : Matrix n n ℚ, P = Q.map Rat.cast
  pos : (P * cx m.J).PosDef
  similitude (g : Op) :
    let G := (g.homology av m).val
    Gᵀ * P * G = (g.chi : ℂ) • P
  flat (h : A.alg.pt qc ≃ₜ A.alg.pt qc)
    (he : ∀ x, pullH ℂ h 2 (pullH ℂ (e.an qc) 2 x) = pullH ℂ (e.an qc) 2 x) :
    let b := m.bettiAlg av ℂ
    let U := LinearMap.toMatrix b b (pullH ℂ h 1)
    U * P * Uᵀ = P

end

def ActionPolar : Prop :=
  ∀ [ExpTheory]
    {A : AGp (Sp qbar)} (av : A.AbVar)
    {n : Type} [Fintype n] [DecidableEq n] (m : A.Mark qc n)
    {ι : Type} [Finite ι] [Nonempty ι] (e : A.alg ⟶ PSpace.rel ι _),
    IsClosedImmersion e.hom → ∃ P, Polar av m e P

structure Match [ExpTheory] (g : Op) (f : SiegelAction) : Prop where
  chi : f.χ = g.chi
  value {d : ℕ} {τ : Mat d} {A : AGp (Sp qbar)} (av : A.AbVar)
    (m : A.Mark qc (Idx d)) (hm : m.J = C τ) :
    f.M τ = (g.homology av m).val

def ActionFamily : Prop :=
  ∀ [ExpTheory] (g : Op) (f : SiegelAction), Match g f →
  ∀ {d} {D : Loc d} {τ}, τ ∈ loc D → IsArithmetic τ →
    ∀ F : FamilyData D τ, f.Stable F

variable {n : Type} [Fintype n] [DecidableEq n]

lemma sim_inv_iff {G P : Matrix n n ℂ} (hG : IsUnit G) {c : ℂ} (hc : c ≠ 0) :
    Gᵀ * P * G = c • P ↔ (Gᵀ)⁻¹ * P * ((Gᵀ)⁻¹)ᵀ = c⁻¹ • P := by
  let := hG.invertible
  rw [transpose_nonsing_inv, transpose_transpose, mul_inv_eq_iff_eq_mul_of_invertible,
    inv_mul_eq_iff_eq_mul_of_invertible, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, eq_inv_smul_iff₀ hc, eq_comm]
lemma SiegelAction.stable_of_fixed_parts (f : SiegelAction)
    {g} {D : Loc g} {τ₀} (F : FamilyData D τ₀) (a : F.Sample)
    {P} (hP : F.FlatPolar P)
    (ha : (f.M a.param)ᵀ * P * f.M a.param = (f.χ : ℂ) • P)
    (fixed : ∀ {d : ℕ} (v : (Fin d → Idx g) → ℂ), Mark.Fixed F.base F.centerMark v →
      ∀ b c : F.Sample,
      tp d ((f.M b.param)ᵀ)⁻¹ *ᵥ v = tp d ((f.M c.param)ᵀ)⁻¹ *ᵥ v) :
    f.Stable F := by
  refine ⟨⟨P, hP, ?_⟩, fixed⟩
  have h : Mark.Fixed F.base F.centerMark (vec2 P) := by
    intro M hM
    rw [tp_vec2, transpose_transpose, hP.mon M hM]
  intro b
  rw [sim_inv_iff (f.unit a.siegel a.arith) f.χ.ne_zero] at ha
  rw [sim_inv_iff (f.unit b.siegel b.arith) f.χ.ne_zero, ← ha]
  apply vec2_injective
  rw [← tp_vec2, ← tp_vec2]
  exact fixed _ h b a

end OAI.NumberTheory.Transcendence.MixedTate.Andre
