module

public import OAI.NumberTheory.Transcendence.Geo.SA.FramePerf
public import OAI.NumberTheory.Transcendence.Eff.FPInt
public import OAI.NumberTheory.Transcendence.Eff.FPCx

/-! # Extract cohomology algorithms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.FramePerf
open CategoryTheory Betti Frame
open scoped BettiEff

/-- Internal cohomology-computation goal.
For an effective PID, obtain FP data. This spells out the desired
algorithms in the cases of ℤ and fields (via FP classification).
Also includes the case of finite coefficients. -/
def frHData (F : Frame) [CoReps F] : ETask :=
  (ALL (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
     [(F.cochain R).Scalar R] [F.Compatible R R] [ERep R],
    enumRing R ⟶ₑ decEqE R ⟶ₑ INPUT i, FP.data R ((F.cochain R).H i)) ∧ₑ
  (BCoef A, finData A ⟶ₑ addGroupOps A ⟶ₑ INPUT i, finData ((F.cochain A).H i))

section
variable (F : Frame) (R : Type) [CommRing R]

@[implicit_reducible] def scalar : (F.cochain R).Scalar R :=
  .ofEnd {
    toFun r := F.post (AddMonoidHom.smul r)
    map_zero' := by rw [map_zero, Frame.post_zero]
    map_add' _ _ := by rw [map_add, Frame.post_add]
    map_one' := by
      apply Cx.Hom.ext
      intro i x
      apply F.eval_ext
      intro s
      rw [eval_post]
      exact one_smul R _
    map_mul' a b := by
      apply Cx.Hom.ext
      intro i x
      apply F.eval_ext
      intro s
      change _ = F.eval ((F.post (AddMonoidHom.smul a)).f i
        ((F.post (AddMonoidHom.smul b)).f i x)) s
      simp [mul_assoc]
  }

lemma get_compatible :
    ∃ _ : (F.cochain R).Scalar R, F.Compatible R R := by
  refine ⟨scalar F R, ?_⟩
  let : (F.cochain R).Scalar R := scalar F R
  constructor
  intro i r x
  exact funext (F.eval_post (AddMonoidHom.smul r) x)

variable [(F.cochain R).Scalar R] [F.Compatible R R]

def evalEquiv (i : ℤ) : (F.gen i → R) ≃ₗ[R] (F.cochain R).E i :=
  LinearEquiv.symm
    { F.eval with map_smul' := fun r x => F.eval_smul r x }

end

lemma finite_data :
    Can (EFR F, frFin F ⟶ₑ frHData F) := by
  eff_intro' F +_
  eff_split
  · eff_intro' R i
    eff_apply FP.cohomology
    · eff
    · eff
    · eff
    · eff_intro j
      let e := evalEquiv F R j
      eff_have : getE e
      · eff_change getE (@Frame.eval F R _ j).symm
        eff
      eff_split
      · eff_split
        · eff
        · eff_intro r x
          eff_via e (r • e.symm x)
          · eff
          · simp
      · eff_apply Vector.data_equiv _ _ _ e
        · eff
        · eff
    · eff
  · eff_intro' A i
    eff_apply FP.finite_cohomology
    · eff
    · eff_intro j
      eff_apply can_finData_transfer _ _ (@Frame.eval F A _ j).symm.toEquiv <;> eff
    · eff

lemma transfer :
    Can (ALL (F G : Frame) [CoReps F] [CoReps G] (f : F ⟶ G) (_ : Weak f),
      frHData F ⟶ₑ frMap f ⟶ₑ
      (BCoef A, addGroupOps A ⟶ₑ
        INPUT i x, FIND y, (f.pull A).H i y = x) ⟶ₑ
      frHData G) := by
  eff_intro' F G f w +data +alg +lift
  let e (A : Type) [AddCommGroup A] (i : ℤ) :=
    AddEquiv.ofBijective _ (w A i)
  eff_have iso : BCoef A, addGroupOps A ⟶ₑ INPUT i, getE (e A i).symm
  · eff_intro' A i
    eff_split
    · eff_intro x
      eff_obtain y hy := lift A i x
      · eff
      · eff
      · eff
      rw [← show e A i y = x from hy]
      simp only [AddEquiv.symm_apply_apply]
      eff
    · eff_change getE ((f.pull A).H i)
      eff
  eff_split
  · eff_intro' R i
    obtain ⟨_,_⟩ := get_compatible F R
    let el : (G.cochain R).H i ≃ₗ[R] (F.cochain R).H i :=
      { e R i with map_smul' := fun r x => (f.pull_linear R).H_smul r x }
    eff_apply FP.of_equiv _ _ _ el.symm
    · eff_apply data eff_fst R i <;> eff
    · eff_apply iso R i <;> eff
  · eff_intro' A i
    eff_apply can_finData_transfer _ _ (e A i).symm.toEquiv
    · eff_apply iso A i <;> eff
    · eff_apply data eff_snd A i <;> eff

lemma model_data :
    Can (EFR F, model F ⟶ₑ frHData F) := by
  eff_intro' F +_ +h
  eff_obtain G _ _ f w := h
  eff_obtain g hg := reverse F G f w
  · eff
  · eff
  · eff
  eff_apply transfer G F g hg.1
  · eff_apply finite_data <;> eff
  · eff
  · eff_intro' A i x
    eff_use (f.pull A).H i x
    · eff
    · exact hg.2 A i x

lemma fr_int :
    Can (ALL (F : Frame) [CoReps F], frHData F ⟶ₑ
      INPUT i, abData ((F.cochain ℤ).H i)) := by
  eff_intro' F +h i
  obtain ⟨_,_⟩ := get_compatible F ℤ
  let := @Cx.moduleH (F.cochain ℤ) i ℤ _ (by assumption)
  eff_apply FP.over_int
  eff_apply h eff_fst ℤ i <;> eff

lemma fr_field :
    Can (ALL (F : Frame) [CoReps F], frHData F ⟶ₑ
      ALL (K : Type) [Field K] [ERep K] [(F.cochain K).Scalar K] [F.Compatible K K],
      enumField K ⟶ₑ INPUT i,
      vectorData K ((F.cochain K).H i) ∧ₑ enumerate ((F.cochain K).H i)) := by
  eff_intro' F +h K i
  eff_apply FP.over_field
  · eff
  · eff_apply h eff_fst K i <;> eff

end OAI.NumberTheory.Transcendence.Effective.FramePerf
