module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PuncturedVariationOperations

/-! # Evaluation and specialization of tensor variations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups Filter _root_.Topology OAI.Analysis.Nash

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

namespace TensorVariation

variable {ι : Type} [Fintype ι] {x y : ι → ℂ} {t : ℂ}

/-- All constituent arc segments are valid, slope functions analytic. -/
def IsDefinedAt (b : TensorVariation x n) (y : ι → ℂ) (t : ℂ) : Prop :=
  b.rec (motive := fun _ _ _ _ => Prop)
    (fun {B} _ _ _ _ a _ =>
      AnalyticAt ℂ a y ∧ B.Valid y (.segment 0 (t * a y)))
    (fun _ _ => And)

def twistDegree (b : TensorVariation x n) : ℕ :=
  b.rec (motive := fun _ _ _ _ => ℕ)
    (fun S _ _ => S.q)
    (fun _ _ c d => c + d)

def cyclicTateVector (b : TensorVariation x n) : n → ℤ :=
  b.rec (motive := fun n _ _ _ => n → ℤ)
    (fun S _ _ => S.cyclicTateVector)
    (fun _ _ c d => vecTensor c d)

section prim

variable {B : PuncturedLineFamily x} (S : ArithmeticLineVariation B n) (a : (ι → ℂ) → ℂ) (ha : NashAt x a)

lemma prim_weight : (prim S a ha).weight = S.wt := rfl

lemma prim_etaleAction : (prim S a ha).etaleAction = S.deck := rfl

lemma prim_hodgeAction :
    (prim S a ha).hodgeAction y t =
      S.hod y (Path.segment 0 (t * a y)).toContinuousMap :=
  rfl

lemma prim_hodgeAction_zero : (prim S a ha).hodgeAction y 0 = S.hod y 0 := by
  rw [prim_hodgeAction, zero_mul, Path.segment_same]
  rfl

lemma prim_auxiliaryFunctions : (prim S a ha).auxiliaryFunctions = insert a S.aux := rfl

lemma prim_twistDegree : (prim S a ha).twistDegree = S.q := rfl

lemma prim_cyclicTateVector : (prim S a ha).cyclicTateVector = S.cyclicTateVector := rfl

lemma prim_isDefinedAt : (prim S a ha).IsDefinedAt y t ↔
    AnalyticAt ℂ a y ∧ B.Valid y (.segment 0 (t * a y)) := Iff.rfl

end prim

section tensor

variable (b : TensorVariation x m) (c : TensorVariation x n)

lemma tensor_weight : (tensor b c).weight = fun i => b.weight i.1 + c.weight i.2 := rfl

lemma tensor_etaleAction : (tensor b c).etaleAction y =
    fun σ => glTens (b.etaleAction y σ, c.etaleAction y σ) := rfl

lemma tensor_hodgeAction : (tensor b c).hodgeAction y t =
    fun z => glTens (b.hodgeAction y t z, c.hodgeAction y t z) := rfl

lemma tensor_auxiliaryFunctions : (tensor b c).auxiliaryFunctions = b.auxiliaryFunctions ∪ c.auxiliaryFunctions := rfl

lemma tensor_twistDegree : (tensor b c).twistDegree = b.twistDegree + c.twistDegree := rfl

lemma tensor_cyclicTateVector : (tensor b c).cyclicTateVector = vecTensor b.cyclicTateVector c.cyclicTateVector := rfl

lemma tensor_cyclicTateVector_cast (R : Type*) [CommRing R] :
    (fun i => ((tensor b c).cyclicTateVector i : R)) =
      vecTensor (fun i => (b.cyclicTateVector i : R)) (fun i => (c.cyclicTateVector i : R)) := by
  funext i
  exact Int.cast_mul _ _

lemma tensor_isDefinedAt :
    (tensor b c).IsDefinedAt y t ↔ b.IsDefinedAt y t ∧ c.IsDefinedAt y t := Iff.rfl

end tensor

theorem finite_auxiliaryFunctions (b : TensorVariation x n) : b.auxiliaryFunctions.Finite := by
  induction b with
  | prim S a _ =>
    rw [prim_auxiliaryFunctions]
    exact S.finite_aux.insert _
  | tensor b c hb hc =>
    rw [tensor_auxiliaryFunctions]
    exact hb.union hc

theorem nash_auxiliaryFunctions (b : TensorVariation x n) (f : (ι → ℂ) → ℂ) : f ∈ b.auxiliaryFunctions → NashAt x f := by
  induction b with
  | prim S a ha =>
    rw [prim_auxiliaryFunctions, Set.mem_insert_iff]
    rintro (rfl | hf)
    · exact ha
    · exact S.nash _ hf
  | tensor b c hb hc =>
    rw [tensor_auxiliaryFunctions, Set.mem_union]
    exact fun h => h.elim hb hc

theorem isDefinedAt_center (b : TensorVariation x n) : b.IsDefinedAt x 0 := by
  induction b with
  | @prim B _ _ _ S a ha =>
    rw [prim_isDefinedAt, zero_mul, Path.segment_same]
    exact ⟨ha.analyticAt, (PuncturedLineFamily.AvoidsPole.zero B.center).valid⟩
  | tensor b c hb hc =>
    rw [tensor_isDefinedAt]
    exact ⟨hb, hc⟩

namespace IsDefinedAt

variable {b : TensorVariation x n}

lemma at_zero (h : b.IsDefinedAt y t) : b.IsDefinedAt y 0 := by
  induction b with
  | prim S a ha =>
    rw [prim_isDefinedAt] at h ⊢
    rw [zero_mul, Path.segment_same]
    exact ⟨h.1, h.2.source.valid⟩
  | tensor b c hb hc =>
    rw [tensor_isDefinedAt] at h ⊢
    exact ⟨hb h.1, hc h.2⟩

lemma adapted (h : b.IsDefinedAt y t) : IsWeightAdapted (b.hodgeAction y t) b.weight := by
  induction b with
  | prim S a ha =>
    rw [prim_isDefinedAt] at h
    rw [prim_hodgeAction, prim_weight]
    exact S.adapted _ _ h.2.mark
  | tensor b c hb hc =>
    rw [tensor_isDefinedAt] at h
    rw [tensor_hodgeAction, tensor_weight]
    exact (hb h.1).tensor (hc h.2)

section

variable {α : Type*} {l : Filter α} {y' : α → (ι → ℂ)} {t' : α → ℂ}

lemma eventually (h : b.IsDefinedAt y t) (hy : Tendsto y' l (𝓝 y)) (ht : Tendsto t' l (𝓝 t)) :
    ∀ᶠ i in l, b.IsDefinedAt (y' i) (t' i) := by
  induction b with
  | prim S a ha =>
    simp only [prim_isDefinedAt] at h ⊢
    have ha' : Tendsto (fun i => a (y' i)) l (𝓝 (a y)) :=
      h.1.continuousAt.tendsto.comp hy
    exact (hy.eventually h.1.eventually_analyticAt).and <|
      h.2.eventually hy (.segment tendsto_const_nhds (ht.mul ha'))
  | tensor b c hb hc =>
    simp only [tensor_isDefinedAt] at h ⊢
    exact (hb h.1).and (hc h.2)

lemma tendsto (h : b.IsDefinedAt y t) (hy : Tendsto y' l (𝓝 y)) (ht : Tendsto t' l (𝓝 t)) :
    Tendsto (fun i => b.hodgeAction (y' i) (t' i)) l (𝓝 (b.hodgeAction y t)) := by
  induction b with
  | prim S a ha =>
    rw [prim_isDefinedAt] at h
    simp only [prim_hodgeAction]
    have ha' : Tendsto (fun i => a (y' i)) l (𝓝 (a y)) :=
      h.1.continuousAt.tendsto.comp hy
    exact S.toPuncturedLineVariation.hod_limit h.2 hy (.segment tendsto_const_nhds (ht.mul ha'))
  | tensor b c hb hc =>
    rw [tensor_isDefinedAt] at h
    simp only [tensor_hodgeAction]
    exact tendsto_hod_tensor (hb h.1) (hc h.2)

end

lemma persistence (h : b.IsDefinedAt y t) :
    ∀ᶠ z in 𝓝 (y, t), b.IsDefinedAt z.1 z.2 :=
  h.eventually (continuous_fst.tendsto (y, t)) (continuous_snd.tendsto (y, t))

lemma continuousAt (h : b.IsDefinedAt y t) :
    ContinuousAt (Function.uncurry b.hodgeAction) (y, t) :=
  h.tendsto (continuous_fst.tendsto (y, t)) (continuous_snd.tendsto (y, t))

lemma eigen (h : b.IsDefinedAt y 0) :
    (fun i => (b.cyclicTateVector i : ℂ)) ∈ hodgeSpace (b.hodgeAction y 0) (-(b.twistDegree : ℤ), -(b.twistDegree : ℤ)) := by
  induction b with
  | prim S a ha =>
    rw [prim_isDefinedAt] at h
    rw [prim_hodgeAction_zero, prim_twistDegree, prim_cyclicTateVector]
    exact S.eigen _ h.2.source.1
  | tensor b c hb hc =>
    rw [tensor_isDefinedAt] at h
    rw [tensor_hodgeAction, tensor_cyclicTateVector_cast, tensor_twistDegree, Nat.cast_add, neg_add]
    have hh := vecTensor_mem_hodgeSpace (hb h.1) (hc h.2)
    simpa only [Prod.mk_add_mk] using hh

lemma fixed (h : b.IsDefinedAt y 0) (σ : GalC) (h' : b.IsDefinedAt (σ ∘ y) 0)
    (comm : ∀ f ∈ b.auxiliaryFunctions, σ (f y) = f (σ ∘ y)) :
    (b.etaleAction y σ).val *ᵥ (fun i => (b.cyclicTateVector i : ℤ_[2])) =
      ((cyclotomicCharacter ℂ 2 σ : ℤ_[2]) ^ b.twistDegree) • fun i => (b.cyclicTateVector i : ℤ_[2]) := by
  induction b with
  | prim S a ha =>
    rw [prim_isDefinedAt] at h h'
    rw [prim_auxiliaryFunctions] at comm
    rw [prim_etaleAction, prim_twistDegree, prim_cyclicTateVector]
    exact S.fixed y σ h.2.source.1 h'.2.source.1 fun f hf => comm f (.inr hf)
  | tensor b c hb hc =>
    rw [tensor_isDefinedAt] at h h'
    rw [tensor_auxiliaryFunctions] at comm
    specialize hb h.1 h'.1 (fun f hf => comm f (.inl hf))
    specialize hc h.2 h'.2 (fun f hf => comm f (.inr hf))
    rw [tensor_etaleAction, tensor_twistDegree, tensor_cyclicTateVector_cast, glTens_val,
      kronecker_mulVec_vecTensor, hb, hc, vecTensor_smul_left, map_smul,
      smul_smul, pow_add]

end IsDefinedAt
end TensorVariation

end OAI.NumberTheory.Transcendence.IteratedPeriods
