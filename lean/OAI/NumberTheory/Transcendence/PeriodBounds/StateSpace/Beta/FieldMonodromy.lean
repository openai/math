module

import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ClosedCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Adapters
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Budget

/-!
# Monodromy of pad fields (*Arithmetic estimates* §E.9)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter Topology
open scoped unitInterval

variable [Digit] {Γ : Type} [Group Γ]

namespace IsIntegralRep

variable {ι : Type} [ft : Fintype ι] {ρ : Γ → Matrix ι ι ℤ}

omit [Digit] in
lemma det_unit [DecidableEq ι] (hρ : IsIntegralRep ρ) (γ : Γ) : IsUnit (ρ γ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (hρ.isUnit γ)

lemma labels_apply (hρ : IsIntegralRep ρ) (R : Region) (γ : Γ) (x) :
    hρ.labels R γ x = R.op (ρ γ) x := by
  classical
  refine Classical.epsilon_spec
    (p := fun (τ : Γ →* Equiv.Perm (Labels (R.all ι))) =>
      ∀ [Fintype ι] γ x, τ γ x = R.op (ρ γ) x) ?_ γ x
  refine ⟨⟨⟨fun γ => (R.aut (hρ.det_unit γ)).toEquiv, ?_⟩, ?_⟩, ?_⟩
  · exact Equiv.ext fun x => show R.op (ρ 1) x = x from by rw [hρ.map_one, R.op_one]
  · exact fun g h => Equiv.ext fun x => (congrArg (fun m => R.op m x) (hρ.map_mul ..)).trans
      (R.op_mul ..)
  · intro f g x
    obtain rfl : f = ft := Subsingleton.elim ..
    rfl

lemma labels_aut [DecidableEq ι] (hρ : IsIntegralRep ρ) (R : Region) (γ : Γ) :
    hρ.labels R γ = (R.aut (hρ.det_unit γ)).toEquiv :=
  Equiv.ext (hρ.labels_apply R γ)

omit [Digit] in
def realHom [DecidableEq ι] (hρ : IsIntegralRep ρ) : Γ →* GL ι ℝ :=
  ((Int.castRingHom ℝ).mapMatrix.toMonoidHom.comp hρ.hom).toHomUnits

end IsIntegralRep

namespace StateSpace

variable [StateLaws]

/-- The action as a homomorphism to the isometry group. -/
def realAction (A : Arena) [A.FlagInterpolation] [A.Fold] (t : Therm) (ι : Type) [Fintype ι] [DecidableEq ι] :
    GL ι ℝ →* (StateSpace A t ι ≃ᵢ StateSpace A t ι) where
  toFun g :=
    { toFun := act g.val
      invFun := act (g⁻¹).val
      isometry_toFun := isometry_act g.det_ne_zero
      left_inv := fun x => by
        rw [← act_mul (g⁻¹).det_ne_zero g.det_ne_zero, Units.inv_mul, act_one]
      right_inv := fun x => by
        rw [← act_mul g.det_ne_zero (g⁻¹).det_ne_zero, Units.mul_inv, act_one] }
  map_one' := IsometryEquiv.ext act_one
  map_mul' g h := IsometryEquiv.ext (act_mul g.det_ne_zero h.det_ne_zero)

variable {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

section
variable {ρ : Γ → Matrix ι ι ℤ} (hρ : IsIntegralRep ρ) (γ : Γ)

include hρ in
lemma monodromy_coe :
    ⇑(monodromy A t ρ γ) = act ((ρ γ).map Int.cast) := by
  classical
  cases nonempty_fintype ι
  exact funext (Classical.epsilon_spec
    (p := fun τ : Γ →* (StateSpace A t ι ≃ᵢ StateSpace A t ι) =>
      ∀ γ x, τ γ x = x.act ((ρ γ).map Int.cast))
    ⟨(realAction A t ι).comp hρ.realHom, fun _ _ => rfl⟩ γ)

include hρ in
lemma wMap_monodromy : WMap (monodromy A t ρ γ) := by
  classical
  cases nonempty_fintype ι
  rw [monodromy_coe hρ]
  exact wMap_act (hρ.det_cast_ne γ)

lemma restrict_act (R : Region) (x : StateSpace A t ι) :
    (x.act ((ρ γ).map Int.cast)).restrict (R.all ι) =
      run (hρ.labels R γ) (x.restrict (R.all ι)) := by
  classical
  cases nonempty_fintype ι
  rw [hρ.labels_aut, restrict_int (hρ.det_unit γ)]
end

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} {Ω : Expo p}
variable {ρ : deck p → Matrix ι ι ℤ}

variable {f : T → StateSpace A t ι}

lemma Hosts.board (hf : Hosts Ω ρ f) (R : Region) :
    A.Hosts Ω (hf.mono.labels R) (fun x => (f x).restrict (R.all ι)) :=
  ⟨fun γ x => by rw [hf.eqv, restrict_act hf.mono],
   Expo.Regular.post hf.span (lipschitz_restrict _)⟩

lemma hosts_of_board (hρ : IsIntegralRep ρ) (hf : Ω.Regular f)
    (h : ∀ R : Region, A.Hosts Ω (hρ.labels R) (fun x => (f x).restrict (R.all ι))) :
    Hosts Ω ρ f := by
  refine ⟨hρ, fun γ x => ?_, hf⟩
  apply ext_rho
  intro n
  exact ((h (.radius n)).eqv γ x).trans (restrict_act hρ _ _ _).symm

lemma Hosts.tensorWith (hf : Hosts Ω ρ f)
    {κ : Type} [Finite κ] {τ} {g : T → StateSpace A t κ} (hg : Hosts Ω τ g) :
    Hosts Ω (fun γ => Matrix.fromBlocks (ρ γ) 0 0 (τ γ))
      (fun x => (f x).tensor (g x)) := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  refine ⟨hf.mono.tensor hg.mono, fun γ x => ?_,
    (Expo.Regular.pair hf.span hg.span).post (FieldRecovery.pair_lip (p := tensor) sq_tensor)⟩
  rw [hf.eqv, hg.eqv, ← act_tensor (hf.mono.det_cast_ne γ) (hg.mono.det_cast_ne γ),
    Matrix.fromBlocks_map, Matrix.map_zero, Matrix.map_zero] <;>
    exact Int.cast_zero

lemma Hosts.redirect (hf : Hosts Ω ρ f) {κ : Type} [Finite κ] (e : ι ≃ κ) :
    Hosts Ω (fun γ => Matrix.reindex e e (ρ γ)) (fun x => (f x).reindex e) := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  refine ⟨hf.mono.reindex e, fun γ x => ?_,
    Expo.Regular.post hf.span (isometry_reindex e).lipschitzWith⟩
  rw [hf.eqv, ← act_reindex (hf.mono.det_cast_ne γ)]; rfl

section
variable {j : Type} [Fintype j] [DecidableEq j] {f : T → StateSpace A t j}
  {ρ : deck p → Matrix j j ℤ}

lemma Hosts.intertwining (hf : Hosts Ω ρ f) (g : Matrix j j ℝ) (hg : g.det ≠ 0)
    {τ : deck p → Matrix j j ℤ}
    (he : ∀ γ, (τ γ).map Int.cast * g = g * (ρ γ).map Int.cast) :
    Hosts Ω τ (fun x => (f x).act g) := by
  have ht := hf.mono.intertwine g hg he
  refine ⟨ht, fun γ x => ?_, Expo.Regular.post hf.span (isometry_act hg).lipschitzWith⟩
  rw [hf.eqv, ← act_mul hg (hf.mono.det_cast_ne γ), ← act_mul (ht.det_cast_ne γ) hg, he]

lemma hosts_const (Ω : Expo p) (x : StateSpace A t j) :
    Hosts Ω (fun _ => 1) (fun _ => x) := by
  refine ⟨.mk' rfl (fun _ _ => (mul_one _).symm), fun γ y => ?_, Expo.Regular.const _ _⟩
  rw [Matrix.map_one _ Int.cast_zero Int.cast_one, act_one]
end

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
