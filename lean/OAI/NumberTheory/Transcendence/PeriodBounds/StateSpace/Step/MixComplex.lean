module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Maxwell
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MixMatrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.TensorMany
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Grade
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Flag
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Complex
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.ComplexTensor

/-!
# Complex Maxwell tensors

Adapting OAI.NumberTheory.Transcendence.Schanuel.Pad.Maxwell. Generated in part from Step.Mix.Real;
common core matrices factored out, short repeated specializations for readability.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rotor.ComplexMixing

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}

open scoped Kronecker
variable [TensorFacts] [ComplexFacts]

section

variable [Finite ι] [Finite κ]

lemma Maxwell_creindex {x : ComplexState A t ι} (hx : x.Maxwell) (e : ι ≃ κ) :
    (x.creindex e).Maxwell := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  intro ν _ _ g h
  have eq : (x.creindex e).cpower ν = (x.cpower ν).creindex ((Equiv.refl _).prodCongr e) :=
    cpile_creindex e (fun _ => x)
  rw [eq, ← idx_move e, label_creindex (mix_nz _ h), hx _ h]

lemma Maxwell_ctensor {x : ComplexState A t ι} {y : ComplexState A t κ} (hx : x.Maxwell) (hy : y.Maxwell) :
    (x.ctensor y).Maxwell := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  intro ν _ _ g h
  apply (isometry_creindex (Equiv.prodSumDistrib ..)).injective
  have eq : ((x.ctensor y).cpower ν).creindex (Equiv.prodSumDistrib ..) =
      (x.cpower ν).ctensor (y.cpower ν) := cpile_ctensor _ _
  rw [← label_creindex (mix_nz _ h), idx_split, eq,
    label_ctensor (mix_nz _ h) (mix_nz _ h), hx _ h, hy _ h]

omit [ComplexFacts] in
lemma cpile_peel (i : κ) (x : κ → ComplexState A t ι) :
    cpile x = ((x i).ctensor (cpile (fun j : {j // j ≠ i} => x j))).creindex
      (DigitBand.peel ι i) := by
  unfold cpile
  rw [Many.pile_peel i x]
  apply address_injective
  rw [address_reindex, address_reindex, address_tensor, address_creindex, address_ctensor,
      address_reindex]
  rfl

lemma Maxwell_cpile {x : κ → ComplexState A t ι} (hx : ∀ i, (x i).Maxwell) :
    (cpile x).Maxwell := by
  revert κ
  apply @nary_induction_fin
  · intro _ _ _ _ _ _ _ _ _ _
    exact thin.allEq _ _
  · intro κ _ _ i ih x hx
    rw [cpile_peel i]
    exact Maxwell_creindex (Maxwell_ctensor (hx i) (ih (fun _ => hx _))) _

variable [GradeFacts] [FlagFacts]
omit [TensorFacts] in
lemma Maxwell_cgradeQ {x : ComplexState A t (ι ⊕ κ)} (hx : x.Maxwell) :
    x.cgradeQ.Maxwell := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  intro ν _ _ g h
  rw [cpower, ← cgradeQ_cpile (fun _ => x),
    ← cgradeQ_label (mix_nz _ h) (mix_nz _ h) 0, ← idx_split,
    label_creindex (mix_nz _ h)]
  exact congrArg (fun z => (z.creindex (Equiv.prodSumDistrib ..)).cgradeQ) (hx _ h)

omit [TensorFacts] in
lemma Maxwell_cgradeK {x : ComplexState A t (ι ⊕ κ)} (hx : x.Maxwell) :
    x.cgradeK.Maxwell := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  intro ν _ _ g h
  rw [cpower, ← cgradeK_cpile (fun _ => x),
    ← cgradeK_label (mix_nz _ h) (mix_nz _ h) 0, ← idx_split,
    label_creindex (mix_nz _ h)]
  exact congrArg (fun z => (z.creindex (Equiv.prodSumDistrib ..)).cgradeK) (hx _ h)

end

variable [Fintype ι] [DecidableEq ι]

omit [TensorFacts] in
lemma label_many [Fintype κ] [DecidableEq κ] {g : Matrix ι ι ℂ} (hg : g.det ≠ 0)
    (x : κ → ComplexState A t ι) :
    (cpile x).label (1 ⊗ₖ g) = cpile (fun i => (x i).label g) := by
  rw [Matrix.one_kronecker]
  exact label_cpile (fun _ => hg) x

omit [TensorFacts] in
lemma Maxwell_label {x : ComplexState A t ι} (hx : x.Maxwell) {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) :
    (x.label g).Maxwell := by
  intro ν _ _ u h
  have eq : (x.label g).cpower ν = (x.cpower ν).label (1 ⊗ₖ g) := (label_many hg _).symm
  rw [eq, ← label_mul (mix_nz _ h) (det_many hg),
    mix_commute, label_mul (det_many hg) (mix_nz _ h), hx u h]

lemma Maxwell_pair {x : ComplexState A t ι} (hx : x.Maxwell)
      (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : star g * g = 1) :
    (x.ctensor x).label (Matrix.fromBlocks (g 0 0 • 1) (g 0 1 • 1)
      (g 1 0 • 1) (g 1 1 • 1)) = x.ctensor x := by
  have eq : (x.cpower (Fin 2)).creindex (slot ι) = x.ctensor x := by
    apply address_injective
    rw [address_creindex, address_cpower, Fin.prod_univ_two, address_ctensor]
    rfl
  rw [← eq, ← idx_two, label_creindex (mix_nz _ hg), hx g hg]

lemma phase {x : ComplexState A t ι} (hx : x.Maxwell) {z : ℂ} (hz : ‖z‖ = 1) :
    x.label (z • 1) = x := by
  have eq : (x.cpower Unit).creindex (Equiv.punitProd _) = x := cpile_unit _
  rw [← eq, ← idx_unit, label_creindex (mix_nz _ (scalar_unit hz)), hx _ (scalar_unit hz)]

lemma Maxwell_neg {x : ComplexState A t ι} (hx : x.Maxwell) :
    x.label (-1) = x := by
  simpa using phase hx (z := -1) (by simp)

lemma Maxwell_scalar {x : ComplexState A t ι} (hx : x.Maxwell) {z : ℂ} (hz : z ≠ 0) :
    x.label (z • 1) = x.dial (Real.log ‖z‖) := by
  obtain ⟨d,c,h,e⟩ := polar (ι := ι) hz
  rw [e, label_mul d (nz (scalar_unit h)), phase hx h]
  exact label_positive_scalar _ _

omit [TensorFacts] in
lemma Maxwell_wire {x : ComplexState A t ι} (hx : x.Maxwell)
      {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) :
    (x.wire g).Maxwell := by
  rw [wire_eq_label]
  exact Maxwell_label hx (by simp [hg])

lemma Maxwell_wire_scalar {x : ComplexState A t ι} (hx : x.Maxwell) {z : ℂ} (hz : z ≠ 0) :
    x.wire (z • 1) = x.dial (-Real.log ‖z‖) := by
  let := invertibleOfNonzero hz
  rw [wire_eq_label, Matrix.inv_smul _ _ (by simp), invOf_eq_inv, inv_one,
    Matrix.transpose_smul, Matrix.transpose_one, Maxwell_scalar hx (inv_ne_zero hz),
    norm_inv, Real.log_inv]

end Rotor.ComplexMixing

theorem MaxwellTensorLaw.of_prerequisites [TensorFacts] [ComplexFacts] [GradeFacts] [FlagFacts]
    : MaxwellTensorLaw where
  Maxwell_creindex := Rotor.ComplexMixing.Maxwell_creindex
  Maxwell_ctensor := Rotor.ComplexMixing.Maxwell_ctensor
  Maxwell_cpile := Rotor.ComplexMixing.Maxwell_cpile
  Maxwell_cgradeQ := Rotor.ComplexMixing.Maxwell_cgradeQ
  Maxwell_cgradeK := Rotor.ComplexMixing.Maxwell_cgradeK

theorem MaxwellActLaw.of_prerequisites [TensorFacts] [ComplexFacts] : MaxwellActLaw where
  Maxwell_label := Rotor.ComplexMixing.Maxwell_label
  Maxwell_neg := Rotor.ComplexMixing.Maxwell_neg
  Maxwell_scalar := Rotor.ComplexMixing.Maxwell_scalar
  Maxwell_pair := Rotor.ComplexMixing.Maxwell_pair
  Maxwell_wire := Rotor.ComplexMixing.Maxwell_wire
  Maxwell_wire_scalar := Rotor.ComplexMixing.Maxwell_wire_scalar

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
