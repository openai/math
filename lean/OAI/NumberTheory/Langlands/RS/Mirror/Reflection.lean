module

public import OAI.NumberTheory.Langlands.RS.FEAPI
public import OAI.NumberTheory.Langlands.MGL.MirabolicAPI
public import OAI.NumberTheory.Langlands.AutVolume
public import OAI.NumberTheory.Langlands.HaveRowPoisson.RowPoissonAPI
import OAI.NumberTheory.Langlands.RS.Mirror
import OAI.NumberTheory.Langlands.FastGL
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import OAI.NumberTheory.Langlands.MGL.QuotBasic

/-!
# Reflection via mirabolic expansion

On equal ranks, the two exponential terms in the reflection relation
come from the zero rows removed in Poisson summation. On adjacent
ranks we have pure reflection.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

open _root_.MeasureTheory Filter Topology MGL

namespace Mirror

open Complex
open scoped Matrix FastGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]
local notation "G" => MGL n (Adele F)
variable {ψ : AddCharacter (Adele F)} {Φ : (v : Place F) → (Fin n → v.Comp) → ℂ}

private abbrev fourier (ψ : AddCharacter (Adele F))
    (Φ : (v : Place F) → (Fin n → v.Comp) → ℂ) :=
  fun v => (ψ.loc v).fourierVec (Φ v)

private def rows (Φ : (v : Place F) → (Fin n → v.Comp) → ℂ) (g : G) :=
  ∑' ξ : Fin n → F, Adele.tensor Φ ((algebraMap F _ ∘ ξ) ᵥ* g.val)

private structure First (ψ : AddCharacter (Adele F)) (f : G → ℂ) : Prop where
  glob : ψ.IsGlobal
  cont : Continuous f
  rat : ∀ γ g, f (rat γ * g) = f g
  cusp : IsCuspidal f
  good : IsGoodWhittaker ψ (whittakerCoeff ψ f)

variable [HaveMirabolic F]

private lemma coeff_tilde {f : G → ℂ} (h : First ψ f) :
    whittakerCoeff ψ⁻¹ (f ∘ contragredient) = tilde (whittakerCoeff ψ f) :=
  HaveMirabolic.coeff_tilde h.glob h.cont h.rat

private lemma dual [HaveTheta F] {f : G → ℂ} (h : First ψ f) :
    First ψ⁻¹ (f ∘ contragredient) where
  glob := h.glob.inv
  cont := h.cont.comp continuous_contragredient
  rat := by
    intro γ g
    simp only [Function.comp_apply, map_mul, contragredient_rat, h.rat]
  cusp := HaveMirabolic.cusp_contra h.cont h.rat h.cusp
  good := by rw [coeff_tilde h]; exact HaveTheta.tilde h.good

variable [NeZero n]

private lemma adj {f : MGL (n+1) (Adele F) → ℂ} (h : First ψ f)
    (Φ : (Fin n → Adele F) → ℂ) (g : G) :
    nSeries (seed .adj (whittakerCoeff ψ f) Φ) g = f (embedUL (Nat.le_succ n) g) :=
  HaveMirabolic.expansion_adj (NeZero.pos n) h.glob h.cont h.rat h.cusp h.good g

variable [HaveRowPoisson F]

private lemma equal {f : G → ℂ} (h : First ψ f) (hΦ : IsPureSB Φ) (g : G) :
    nSeries (seed .equal (whittakerCoeff ψ f) (Adele.tensor Φ)) g =
      f g * (rows Φ g - Adele.tensor Φ 0) := by
  classical
  refine (HaveMirabolic.expansion_theta (NeZero.pos n) h.glob h.cont h.rat h.cusp h.good
    (HaveRowPoisson.rapid hΦ) g).trans ?_
  have hz : algebraMap F (Adele F) ∘ (0 : Fin n → F) = 0 := by
    funext i
    exact map_zero _
  rw [rows, ← (HaveRowPoisson.summable hΦ g).tsum_subtype_add_tsum_subtype_compl {0}]
  simp [hz]
  exact Or.inl rfl

variable [HaveTheta F]

private def error (b : Balanced) (f : MGL (b.rank n) (Adele F) → ℂ) : G → ℂ :=
  match b with
  | .equal => fun g => f (centered g)
  | .adj => fun _ => 0

private lemma reflects (b : Balanced) {f : MGL (b.rank n) (Adele F) → ℂ}
    (h : First ψ f) (hΦ : IsPureSB Φ) {c} (he : SplitEigen c f) :
    Reflects b c
      (seed b (whittakerCoeff ψ f) (Adele.tensor Φ))
      (seed b (tilde (whittakerCoeff ψ f)) (Adele.tensor (fourier ψ Φ))) (error b f)
      (Adele.tensor Φ 0) (Adele.tensor (fourier ψ Φ) 0) := by
  rw [← coeff_tilde h]
  cases b with
  | equal =>
    intro t g
    have hp : rows Φ (fiber t g) =
        exp (-t) * rows (fourier ψ Φ) (contragredient (fiber t g)) := by
      rw [rows, HaveRowPoisson.poisson h.glob hΦ, detNorm_fiber, ofReal_exp, exp_neg]
      rfl
    have e : f (fiber t g) = exp (c * t) * f (centered g) := he _ _
    have fd : IsPureSB (fourier ψ Φ) := HaveRowPoisson.fourier h.glob hΦ
    rw [equal h hΦ, equal (dual h) fd, Function.comp_apply, contragredient_contragredient, hp, e]
    simp only [error, twist, zero_mul, exp_zero]
    ring
  | adj =>
    intro t g
    simp only [error]
    rw [adj h, adj (dual h), Function.comp_apply, contragredient_embedUL,
      contragredient_contragredient, ← exp_add,
      show (-t : ℂ) + twist .adj * -t = twist .adj * t by rw [twist]; ring,
      sub_self, mul_zero]

omit [HaveMirabolic F] in
private lemma strong (b : Balanced) {W : MGL (b.rank n) (Adele F) → ℂ}
    (h : IsGoodWhittaker ψ W) (hΦ : IsPureSB Φ) :
    StrongThetaSeed ψ (seed b W (Adele.tensor Φ)) := by
  cases b with
  | equal => exact HaveTheta.equal (NeZero.pos n) h hΦ.continuous (HaveRowPoisson.rapid hΦ)
  | adj => exact HaveTheta.adj (NeZero.pos n) h

omit [HaveMirabolic F] [HaveTheta F] [NeZero n] [HaveRowPoisson F] in
private lemma residue (b : Balanced)
    (f : MGL (b.rank n) (Adele F) → ℂ) (φ : G → ℂ) :
    residuePair b f φ = ∫ g, error b f g * φ (centered g) ∂(autoMeasure n F) := by
  cases b
  · rfl
  · simp [residuePair, error]

theorem haveGlobal [HasFiniteVolume] : HaveGlobalFE F where
  poles {m} hm b {_} hψ {f φ} hc hr hf hw hφ {_ _} he he' {_} hΦ := by
    have : NeZero m := ⟨hm.ne'⟩
    simp only [residue]
    exact fe hψ hφ (strong b hw hΦ)
      (strong b (HaveTheta.tilde hw) (HaveRowPoisson.fourier hψ hΦ))
      (reflects b ⟨hψ, hc, hr, hf, hw⟩ hΦ he) he'
      (HaveMirabolic.coeff_tilde hψ.inv hφ.continuous hφ.rat)

end Mirror

end OAI.NumberTheory.Langlands.RS
