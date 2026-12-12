module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Maxwell
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MixMatrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.TensorMany
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Grade
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Flag

/-!
# Real Maxwell tensors

Adapting OAI.NumberTheory.Transcendence.Schanuel.Pad.Maxwell. Complex file is mechanically similar;
common core matrices factored out, short repeated specializations for readability.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rotor.RealMixing

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}

open scoped Kronecker
variable [TensorFacts] [ActionFacts]

section

variable [Finite ι] [Finite κ]

lemma RMaxwell_reindex {x : StateSpace A t ι} (hx : x.RMaxwell) (e : ι ≃ κ) :
    (x.reindex e).RMaxwell := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  intro ν _ _ g h
  have eq : (x.reindex e).power ν = (x.power ν).reindex ((Equiv.refl _).prodCongr e) :=
    pile_reindex e (fun _ => x)
  rw [eq, ← idx_move e, act_reindex (mix_nz _ h), hx _ h]

lemma RMaxwell_tensor {x : StateSpace A t ι} {y : StateSpace A t κ} (hx : x.RMaxwell) (hy : y.RMaxwell) :
    (x.tensor y).RMaxwell := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  intro ν _ _ g h
  apply (isometry_reindex (Equiv.prodSumDistrib ..)).injective
  have eq : ((x.tensor y).power ν).reindex (Equiv.prodSumDistrib ..) =
      (x.power ν).tensor (y.power ν) := pile_tensor _ _
  rw [← act_reindex (mix_nz _ h), idx_split, eq,
    act_tensor (mix_nz _ h) (mix_nz _ h), hx _ h, hy _ h]

lemma RMaxwell_pile {x : κ → StateSpace A t ι} (hx : ∀ i, (x i).RMaxwell) :
    (pile x).RMaxwell := by
  revert κ
  apply @nary_induction_fin
  · intro _ _ _ _ _ _ _ _ _ _
    exact thin.allEq _ _
  · intro κ _ _ i ih x hx
    rw [Many.pile_peel i]
    exact RMaxwell_reindex (RMaxwell_tensor (hx i) (ih (fun _ => hx _))) _

variable [GradeFacts] [FlagFacts]
omit [TensorFacts] in
lemma RMaxwell_gradeQ {x : StateSpace A t (ι ⊕ κ)} (hx : x.RMaxwell) :
    x.gradeQ.RMaxwell := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  intro ν _ _ g h
  rw [power, ← gradeQ_pile (fun _ => x),
    ← gradeQ_act (mix_nz _ h) (mix_nz _ h) 0, ← idx_split,
    act_reindex (mix_nz _ h)]
  exact congrArg (fun z => (z.reindex (Equiv.prodSumDistrib ..)).gradeQ) (hx _ h)

omit [TensorFacts] in
lemma RMaxwell_gradeK {x : StateSpace A t (ι ⊕ κ)} (hx : x.RMaxwell) :
    x.gradeK.RMaxwell := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  intro ν _ _ g h
  rw [power, ← gradeK_pile (fun _ => x),
    ← gradeK_act (mix_nz _ h) (mix_nz _ h) 0, ← idx_split,
    act_reindex (mix_nz _ h)]
  exact congrArg (fun z => (z.reindex (Equiv.prodSumDistrib ..)).gradeK) (hx _ h)

end

variable [Fintype ι] [DecidableEq ι]

omit [TensorFacts] in
lemma act_many [Fintype κ] [DecidableEq κ] {g : Matrix ι ι ℝ} (hg : g.det ≠ 0)
    (x : κ → StateSpace A t ι) :
    (pile x).act (1 ⊗ₖ g) = pile (fun i => (x i).act g) := by
  rw [Matrix.one_kronecker]
  exact act_pile (fun _ => hg) x

omit [TensorFacts] in
lemma RMaxwell_act {x : StateSpace A t ι} (hx : x.RMaxwell) {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) :
    (x.act g).RMaxwell := by
  intro ν _ _ u h
  have eq : (x.act g).power ν = (x.power ν).act (1 ⊗ₖ g) := (act_many hg _).symm
  rw [eq, ← act_mul (mix_nz _ h) (det_many hg),
    mix_commute, act_mul (det_many hg) (mix_nz _ h), hx u h]

lemma RMaxwell_pair {x : StateSpace A t ι} (hx : x.RMaxwell)
      (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : star g * g = 1) :
    (x.tensor x).act (Matrix.fromBlocks (g 0 0 • 1) (g 0 1 • 1)
      (g 1 0 • 1) (g 1 1 • 1)) = x.tensor x := by
  have eq : (x.power (Fin 2)).reindex (slot ι) = x.tensor x := by
    apply address_injective
    rw [address_reindex, address_power, Fin.prod_univ_two, address_tensor]
    rfl
  rw [← eq, ← idx_two, act_reindex (mix_nz _ hg), hx g hg]

lemma phase {x : StateSpace A t ι} (hx : x.RMaxwell) {z : ℝ} (hz : ‖z‖ = 1) :
    x.act (z • 1) = x := by
  have eq : (x.power Unit).reindex (Equiv.punitProd _) = x := pile_unit _
  rw [← eq, ← idx_unit, act_reindex (mix_nz _ (scalar_unit hz)), hx _ (scalar_unit hz)]

lemma RMaxwell_neg {x : StateSpace A t ι} (hx : x.RMaxwell) :
    x.act (-1) = x := by
  simpa using phase hx (z := -1) (by simp)

lemma RMaxwell_scalar {x : StateSpace A t ι} (hx : x.RMaxwell) {z : ℝ} (hz : z ≠ 0) :
    x.act (z • 1) = x.dial (Real.log ‖z‖) := by
  obtain ⟨d,c,h,e⟩ := polar (ι := ι) hz
  rw [e, act_mul d (nz (scalar_unit h)), phase hx h]
  rw [dial, dialMatrix_eq]; rfl

end Rotor.RealMixing

theorem RMaxwellTensorLaw.of_prerequisites [TensorFacts] [ActionFacts] [GradeFacts] [FlagFacts]
    : RMaxwellTensorLaw where
  RMaxwell_reindex := Rotor.RealMixing.RMaxwell_reindex
  RMaxwell_tensor := Rotor.RealMixing.RMaxwell_tensor
  RMaxwell_pile := Rotor.RealMixing.RMaxwell_pile
  RMaxwell_gradeQ := Rotor.RealMixing.RMaxwell_gradeQ
  RMaxwell_gradeK := Rotor.RealMixing.RMaxwell_gradeK

theorem RMaxwellActLaw.of_prerequisites [TensorFacts] [ActionFacts] : RMaxwellActLaw where
  RMaxwell_act := Rotor.RealMixing.RMaxwell_act
  RMaxwell_neg := Rotor.RealMixing.RMaxwell_neg
  RMaxwell_scalar := Rotor.RealMixing.RMaxwell_scalar
  RMaxwell_pair := Rotor.RealMixing.RMaxwell_pair

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
