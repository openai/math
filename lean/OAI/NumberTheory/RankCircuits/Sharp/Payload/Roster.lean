module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Grid
public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Errors

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


/-- Field-dependent overhead constant (choose H field-dependent as in Stage). -/
def overhead (A H : ℝ) :=
  1 + H * (1000 * H * (A * H)) * (3000*A) + H

namespace Stage

variable [NumberField K] (s : Stage K)

/-- Sensors: one per prefix lane, then one per call and grid sample. -/
abbrev Sensor := (Fin s.L) ⊕ (s.Call × Fin s.samples)

def spot : s.Sensor → s.Spot
  | .inl _ => s.central
  | .inr (_, i) => s.sample i

lemma roster_hard (h : s.soft = false) :
    (Fintype.card s.Sensor : ℝ) ≤ overhead s.A s.H * s.L * (s.g + log s.L) := by
  let b := s.g + log s.L
  have hb : 1 ≤ b := by unfold b; linarith [s.huge,s.log0]
  have hh := s.H0
  have ha := s.A0
  have rt := row_count.trans s.highD
  have ht : 0 ≤ s.tokens := (Nat.cast_nonneg _).trans s.key_count
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  push_cast
  calc
    _ ≤ s.L * b + s.H * s.tokens * (3000*s.A) := add_le_add
      (le_mul_of_one_le_right (by positivity) hb)
      (mul_le_mul (mul_le_mul rt s.key_count (by positivity) hh.le)
        (s.samples_hard h) (by positivity) (by positivity))
    _ = (1 + s.H * (1000*s.H*(s.A*s.H))*(3000*s.A)) * s.L * b := by
      unfold tokens R M P deep b
      ring
    _ ≤ overhead s.A s.H * s.L * b := by
      have : 0 < b := by linarith
      gcongr
      exact le_add_of_nonneg_right hh.le

def initial : Fin s.m ↪ s.Sensor where
  toFun i := .inl (Fin.castLE s.scale.lower i)
  inj' := by
    intro i j he
    have hv := congrArg Fin.val (Sum.inl.inj he)
    exact Fin.ext hv

def bare := Finset.univ.map s.initial

open scoped Classical in
def pad := Finset.univ \ s.bare

lemma pad_prefix (j : Fin s.L) (h : Sum.inl j ∈ s.pad) : ¬ j.val < s.m := by
  classical
  intro hj
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_map.mpr ⟨⟨_,hj⟩, Finset.mem_univ _, rfl⟩)

lemma bare_cost (b : Band) :
    ∑ i ∈ s.bare, ((s.spot i).band b).ell = s.m * (b.ell + 4*s.dust) := by
  rw [bare, Finset.sum_map]
  change ∑ _i : Fin s.m, (s.central.band b).ell = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, s.central.width]
  rfl

def far (j : s.Call) := 2*s.t j + dim K

open scoped Classical in
def sensitivity (j : s.Call) (σ : Arch K) :=
  if row σ = j.1 then 2*s.t j else s.far j

lemma at_focus (j : s.Call) : s.sensitivity j (s.focus j) = 2*s.t j := by
  rw [sensitivity]
  exact ite_eq_left (InfinitePlace.mk_embedding j.1)

def precision : s.Sensor → Arch K → ℝ
  | .inl _ => fun _ => 2*s.g
  | .inr (j,_) => s.sensitivity j

lemma sensitivity_ge (j σ) : 10 ≤ s.sensitivity j σ := by
  unfold sensitivity far
  split <;> linarith [s.precise j, s.huge, dim_ge (K := K)]

lemma precision_ge (i σ) : 10 ≤ s.precision i σ := by
  rcases i with _|⟨j,_⟩
  · rw [precision]; linarith [s.huge]
  · exact s.sensitivity_ge j σ

lemma precision_star (i σ) : s.precision i (star σ) = s.precision i σ := by
  rcases i with _|⟨j,_⟩
  · rfl
  · simp only [precision, sensitivity]
    rw [row_star]

variable [IsTotallyComplex K]

lemma errors_single (j : s.Call) :
    ∑ σ, exp (-(s.sensitivity j σ)) ≤ 3 * exp (-(2*s.t j)) := by
  classical
  have bound σ : exp (-(s.sensitivity j σ)) ≤
      (if row σ = j.1 then exp (-(2*s.t j)) else 0) + exp (-(s.far j)) := by
    unfold sensitivity
    split
    · exact le_add_of_nonneg_right (exp_pos _).le
    · simp
  apply (Finset.sum_le_sum (fun σ _ => bound σ)).trans
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    row_filter, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, arch_count]
  have : dim K * exp (-(s.far j)) ≤ exp (-(2*s.t j)) := soak (by unfold far; linarith)
  push_cast
  linarith

lemma errors_call (j : s.Call) :
    s.samples * ∑ σ, exp (-(s.sensitivity j σ)) ≤ exp (-(s.t j)) := by
  apply (mul_le_mul s.samples_all (s.errors_single j) (by positivity) (exp_pos _).le).trans
  rw [mul_left_comm, ← exp_add]
  exact soak (by linarith [s.precise j,s.huge])

lemma errors :
    ∑ i, ∑ σ, exp (-(s.precision i σ)) ≤ dim K * s.L * exp (-s.g) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [precision, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, arch_count]
  nth_rw 1 [← add_halves (dim K * s.L * exp (-s.g))]
  apply add_le_add
  · have h : 2 * exp (-(2*s.g)) ≤ exp (-s.g) := soak (by linarith [s.huge])
    have hd : 0 < dim K := by linarith [dim_ge (K := K)]
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ dim K * s.L by positivity)]
  · exact (Finset.sum_le_sum (fun j _ => s.errors_call j)).trans s.budget

end Stage

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
