module

public import OAI.NumberTheory.Langlands.Param.HomDim

/-!
# Factors of a parameter
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G]

section
variable {P : Param G} (Q : Param G)

theorem Simple.mult_eq_homDim (hp : P.Simple) : P.mult Q = P.homDim Q := by
  classical
  rw [mult_eq_count, hp.count_eq_homDim _ (fun _ => simple_of_mem_factors), sum_factors]

theorem mult_pos : 0 < P.mult Q ↔ P ∈ Q.factors := by
  classical
  rw [mult_eq_count, Multiset.count_pos]

theorem mult_eq_zero : P.mult Q = 0 ↔ P ∉ Q.factors := by
  rw [← mult_pos, not_lt, nonpos_iff_eq_zero]

theorem mult_eq_zero_of_not_simple (hp : ¬ P.Simple) : P.mult Q = 0 :=
  (mult_eq_zero Q).mpr (mt simple_of_mem_factors hp)

end

variable (P Q : Param G)

/-- The multiset of simple summands is unique. -/
theorem factors_eq {s : Multiset (Param G)} (h : ∀ A ∈ s, A.Simple)
    (he : s.sum = P) : P.factors = s := by
  classical
  ext A
  rw [← mult_eq_count]
  by_cases ha : A.Simple
  · rw [ha.count_eq_homDim s h, ha.mult_eq_homDim, he]
  · rw [mult_eq_zero_of_not_simple _ ha, Multiset.count_eq_zero.mpr (mt (h _) ha)]

@[simp] theorem factors_add : (P + Q).factors = P.factors + Q.factors :=
  factors_eq _ (fun _ ha => (Multiset.mem_add.mp ha).elim
    simple_of_mem_factors simple_of_mem_factors) (by simp)

/-- The additive map for `factors`. -/
def factorsHom : Param G →+ Multiset (Param G) where
  toFun x := x.factors
  map_zero' := factors_zero ..
  map_add' _ _ := factors_add ..

@[simp] theorem factorsHom_apply (x : Param G) : factorsHom x = x.factors := rfl

@[simp] theorem factors_sum {ι : Type*} (s : Finset ι) (p : ι → Param G) :
    (∑ i ∈ s, p i).factors = ∑ i ∈ s, (p i).factors :=
  map_sum factorsHom p s

@[simp] theorem factors_multiset_sum (s : Multiset (Param G)) :
    s.sum.factors = (s.map (·.factors)).sum :=
  map_multiset_sum factorsHom s

@[simp] theorem factors_nsmul (n : ℕ) (x : Param G) :
    (n • x).factors = n • x.factors :=
  map_nsmul factorsHom n x

@[simp] theorem mult_zero : P.mult 0 = 0 := by
  classical
  simp [mult_eq_count]

@[simp] theorem mult_add (R : Param G) : P.mult (Q + R) = P.mult Q + P.mult R := by
  classical
  simp [mult_eq_count]

/-- The additive map for `mult`. -/
def multHom : Param G →+ ℕ where
  toFun x := P.mult x
  map_zero' := mult_zero ..
  map_add' _ _ := mult_add ..

@[simp] theorem multHom_apply (x : Param G) : (multHom P) x = P.mult x := rfl

@[simp] theorem mult_sum {ι : Type*} (s : Finset ι) (p : ι → Param G) :
    P.mult (∑ i ∈ s, p i) = ∑ i ∈ s, P.mult (p i) :=
  map_sum (multHom P) p s

@[simp] theorem mult_multiset_sum (s : Multiset (Param G)) :
    P.mult s.sum = (s.map (P.mult ·)).sum :=
  map_multiset_sum (multHom P) s

@[simp] theorem mult_nsmul (n : ℕ) (x : Param G) :
    P.mult (n • x) = n * P.mult x :=
  map_nsmul (multHom P) n x

theorem factors_le_iff : P.factors ≤ Q.factors ↔ P ≤ Q := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := exists_add_of_le h
    exact ⟨s.sum, by simpa using congr_arg Multiset.sum hs⟩
  · rintro ⟨R, rfl⟩
    rw [factors_add]
    exact le_self_add

theorem le_iff_mult : P ≤ Q ↔ ∀ A : Param G, A.mult P ≤ A.mult Q := by
  classical
  rw [← factors_le_iff, Multiset.le_iff_count]
  simp only [mult_eq_count]

theorem le_iff_homDim :
    P ≤ Q ↔ ∀ A : Param G, A.Simple → A.homDim P ≤ A.homDim Q := by
  constructor
  · intro h A _
    exact homDim_mono _ _ le_rfl h
  · intro h
    rw [le_iff_mult]
    intro A
    by_cases ha : A.Simple
    · simpa only [ha.mult_eq_homDim] using h A ha
    · simp [mult_eq_zero_of_not_simple _ ha]

variable {P Q}

theorem ext_mult (h : ∀ A : Param G, A.mult P = A.mult Q) : P = Q :=
  le_antisymm ((le_iff_mult ..).mpr fun A => (h A).le) ((le_iff_mult ..).mpr fun A => (h A).ge)

theorem ext_homDim (h : ∀ A : Param G, A.Simple → A.homDim P = A.homDim Q) : P = Q :=
  le_antisymm ((le_iff_homDim ..).mpr fun A ha => (h A ha).le)
    ((le_iff_homDim ..).mpr fun A ha => (h A ha).ge)

theorem Simple.factors (hp : P.Simple) : P.factors = {P} :=
  factors_eq _ (by simp [hp]) (by simp)

@[simp] theorem factors_one : (1 : Param G).factors = {1} :=
  simple_one.factors

@[simp] theorem factors_line (χ : G →ₜ* ℂ) : (line χ).factors = {line χ} :=
  (simple_line χ).factors

@[simp] theorem factors_lineUnit (χ : G →ₜ* ℂˣ) :
    (lineUnit χ).factors = {lineUnit χ} := factors_line _

theorem factors_singleton : P.factors = {Q} ↔ P = Q ∧ P.Simple := by
  constructor
  · intro h
    have : P = Q := by simpa using congr_arg Multiset.sum h
    subst Q
    exact ⟨rfl, simple_of_mem_factors (P := P) (by simp [h])⟩
  · rintro ⟨rfl, hs⟩
    exact hs.factors

theorem Simple.mult [DecidableEq (Param G)] (hq : Q.Simple) :
    P.mult Q = if P = Q then 1 else 0 := by
  simp [mult_eq_count, hq.factors, Multiset.count_singleton]

theorem Simple.mult_self (hp : P.Simple) : P.mult P = 1 := by
  classical
  simp [hp.mult]

theorem Simple.nsmul_le_iff (hp : P.Simple) (n : ℕ) :
    n • P ≤ Q ↔ n ≤ P.mult Q := by
  classical
  rw [← factors_le_iff, factors_nsmul, hp.factors, Multiset.nsmul_singleton, mult_eq_count,
    Multiset.le_count_iff_replicate_le]

theorem mult_nsmul_le (P Q : Param G) : (P.mult Q) • P ≤ Q := by
  by_cases hp : P.Simple
  · exact (hp.nsmul_le_iff _).mpr le_rfl
  · simp [mult_eq_zero_of_not_simple _ hp]

theorem Simple.mem_factors (hp : P.Simple) : P ∈ Q.factors ↔ P ≤ Q := by
  rw [← mult_pos, Nat.succ_le_iff.symm, ← hp.nsmul_le_iff]
  simp

theorem mem_factors : P ∈ Q.factors ↔ P.Simple ∧ P ≤ Q :=
  ⟨fun h => ⟨simple_of_mem_factors h, le_of_mem_factors h⟩,
    fun h => h.1.mem_factors.mpr h.2⟩

theorem Simple.le_iff (hp : P.Simple) : P ≤ Q ↔ 0 < P.homDim Q := by
  rw [← hp.mem_factors, ← mult_pos, hp.mult_eq_homDim]

theorem Simple.le_simple (hp : P.Simple) (hq : Q.Simple) : P ≤ Q ↔ P = Q := by
  rw [← hp.mem_factors, hq.factors, Multiset.mem_singleton]

theorem Simple.le_add_iff (hp : P.Simple) (R : Param G) : P ≤ Q + R ↔ P ≤ Q ∨ P ≤ R := by
  simp only [← hp.mem_factors, factors_add, Multiset.mem_add]

theorem Simple.eq_zero_or_eq_of_le (hq : Q.Simple) (h : P ≤ Q) : P = 0 ∨ P = Q := by
  by_cases hp : P = 0
  · exact .inl hp
  obtain ⟨A, ha, hs⟩ := exists_simple_le hp
  have e := (hs.le_simple hq).mp (ha.trans h)
  subst A
  exact .inr (le_antisymm h ha)

theorem Simple.eq_zero_or_eq_zero (h : (P + Q).Simple) : P = 0 ∨ Q = 0 := by
  rcases h.le_add_iff Q |>.mp (le_rfl (a := P + Q)) with hp | hq
  · exact .inr (by simpa using hp)
  · exact .inl (by simpa using hq)

theorem simple_iff : P.Simple ↔ P ≠ 0 ∧ ∀ A B : Param G, P = A + B → A = 0 ∨ B = 0 := by
  constructor
  · intro hp
    refine ⟨hp.ne_zero, ?_⟩
    rintro A B rfl
    exact hp.eq_zero_or_eq_zero
  · rintro ⟨hp, h⟩
    obtain ⟨A, ⟨B, rfl⟩, hs⟩ := exists_simple_le hp
    rwa [(h A B rfl).resolve_left hs.ne_zero, add_zero]

theorem simple_iff_homDim : P.Simple ↔ P.homDim P = 1 := by
  classical
  constructor
  · intro hp
    simp [hp.homDim hp]
  · intro h
    rw [simple_iff]
    refine ⟨by rintro rfl; simp at h, ?_⟩
    rintro A B rfl
    by_contra! hn
    have ha := A.homDim_self_pos_iff.mpr hn.1
    have hb := B.homDim_self_pos_iff.mpr hn.2
    simp only [homDim_add_left, homDim_add_right] at h
    omega

theorem homDim_eq_sum (P Q : Param G) :
    P.homDim Q = (P.factors.map (·.mult Q)).sum := by
  conv_lhs => rw [← P.sum_factors, homDim_multiset_sum_left]
  congr 1
  exact Multiset.map_congr rfl fun _ h => ((simple_of_mem_factors h).mult_eq_homDim Q).symm

theorem homDim_pos : 0 < P.homDim Q ↔ ∃ A ∈ P.factors, A ∈ Q.factors := by
  induction P using simple_induction with
  | zero => simp
  | simple A ha => simp [← ha.mult_eq_homDim, mult_pos, ha.factors]
  | add _ _ h₁ h₂ => simp [h₁, h₂, or_and_right, exists_or]

theorem card_factors_le (P : Param G) : P.factors.card ≤ P.dim := by
  induction P using simple_induction with
  | zero => simp
  | simple A ha =>
    rw [ha.factors, Multiset.card_singleton]
    exact ha.dim_pos
  | add _ _ h₁ h₂ =>
    rw [factors_add, Multiset.card_add, dim_add]
    exact add_le_add h₁ h₂

end OAI.NumberTheory.Langlands.Param
