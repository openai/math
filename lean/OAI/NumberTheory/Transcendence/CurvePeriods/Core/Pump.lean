module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Variable changes (pumps) in the selected lanes

Variable set `ℓ × σ`: lanes × samples. In a pump step we select lanes by an injection
`e : ι ↪ ℓ`, then apply linear changes of these variables, independently for each sample.
Thus on monomials, the total degree in each selected block, and degrees off the selected
lanes, are preserved (`SameGrade`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open MvPolynomial

variable {ι ℓ σ : Type*} [Fintype ι]

/-- Degree in one selected block. -/
def blockDeg (e : ι ↪ ℓ) (d : ℓ × σ →₀ ℕ) (i : σ) : ℕ :=
  ∑ j, d (e j, i)

structure SameGrade (e : ι ↪ ℓ) (d d' : ℓ × σ →₀ ℕ) : Prop where
  off (l : ℓ) : l ∉ Set.range e → ∀ i, d (l, i) = d' (l, i)
  block : blockDeg e d = blockDeg e d'

lemma blockDeg_add (e : ι ↪ ℓ) (d d' : ℓ × σ →₀ ℕ) :
    blockDeg e (d + d') = blockDeg e d + blockDeg e d' := by
  ext; simp [blockDeg, Finset.sum_add_distrib]

namespace SameGrade

variable {e : ι ↪ ℓ} {a b c d : ℓ × σ →₀ ℕ}

@[refl]
lemma refl (e : ι ↪ ℓ) (a : ℓ × σ →₀ ℕ) : SameGrade e a a :=
  ⟨fun _ _ _ => rfl, rfl⟩

@[symm]
lemma symm (h : SameGrade e a b) : SameGrade e b a :=
  ⟨fun l hl i => (h.off l hl i).symm, h.block.symm⟩

lemma trans (hab : SameGrade e a b) (hbc : SameGrade e b c) : SameGrade e a c :=
  ⟨fun l hl i => (hab.off l hl i).trans (hbc.off l hl i), hab.block.trans hbc.block⟩

instance : Trans (SameGrade (σ := σ) e) (SameGrade e) (SameGrade e) := ⟨trans⟩

lemma add (hab : SameGrade e a b) (hcd : SameGrade e c d) : SameGrade e (a + c) (b + d) :=
  ⟨fun l hl i => congrArg₂ (·+·) (hab.off l hl i) (hcd.off l hl i),
   by rw [blockDeg_add, blockDeg_add, hab.block, hcd.block]⟩

lemma single (e : ι ↪ ℓ) (j k : ι) (i : σ) (n : ℕ) :
    SameGrade e (Finsupp.single (e j, i) n) (Finsupp.single (e k, i) n) := by
  classical
  constructor
  · intro l hl i'
    have ne (x : ι) : e x ≠ l := fun h => hl ⟨x, h⟩
    simp [ne]
  · ext i'
    by_cases h : i = i' <;> simp [blockDeg, Finsupp.single_apply, h]

end SameGrade

lemma sum_eq_block_add_off {A : Type*} [AddCommMonoid A] [Fintype ℓ] [DecidableEq ℓ]
    (e : ι ↪ ℓ) (f : ℓ → A) :
    ∑ l, f l = ∑ j, f (e j) + ∑ l ∈ (Finset.univ.map e)ᶜ, f l := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.map e), Finset.sum_map]

variable {e : ι ↪ ℓ} {d d' : ℓ × σ →₀ ℕ}

lemma SameGrade.sum_eq [Fintype ℓ] (h : SameGrade e d d') (i : σ) :
    ∑ l, d (l, i) = ∑ l, d' (l, i) := by
  classical
  rw [sum_eq_block_add_off e]
  conv_rhs => rw [sum_eq_block_add_off e]
  refine congrArg₂ (·+·) (congrFun h.block i)
    (Finset.sum_congr rfl fun l hl => h.off l ?_ i)
  simpa [Set.mem_range] using hl

lemma SameGrade.degree_eq [Finite ℓ] [Finite σ] (h : SameGrade e d d') : d.degree = d'.degree := by
  let := Fintype.ofFinite ℓ
  let := Fintype.ofFinite σ
  simp [Finsupp.degree_eq_sum, Fintype.sum_prod_type_right, h.sum_eq]

section Mass

variable [Fintype σ]

/-- Degree in a lane summed over samples, weighted by sample scales. -/
def laneMass (w : σ → ℕ) (d : ℓ × σ →₀ ℕ) (l : ℓ) : ℝ :=
  ∑ i, (w i : ℝ) * d (l, i)

/-- Sum of selected lane masses. -/
def blockMass (e : ι ↪ ℓ) (w : σ → ℕ) (d : ℓ × σ →₀ ℕ) : ℝ :=
  ∑ j, laneMass w d (e j)

/-- Weighted sum of selected lane masses. -/
def charge (e : ι ↪ ℓ) (w : σ → ℕ) (ν : ι → ℝ) (d : ℓ × σ →₀ ℕ) : ℝ :=
  ∑ j, ν j * laneMass w d (e j)

variable (e) (w : σ → ℕ)

lemma blockMass_eq_sum (d : ℓ × σ →₀ ℕ) :
    blockMass e w d = ∑ i, (w i : ℝ) * blockDeg e d i := by
  simp only [blockMass, laneMass, blockDeg, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_comm

lemma SameGrade.blockMass_eq {e : ι ↪ ℓ} (h : SameGrade e d d') :
    blockMass e w d = blockMass e w d' := by
  simp only [blockMass_eq_sum, h.block]

lemma SameGrade.laneMass_off {e : ι ↪ ℓ} (h : SameGrade e d d') {l} (hl : l ∉ Set.range e) :
    laneMass w d l = laneMass w d' l := by
  simp only [laneMass, h.off l hl]

lemma laneMass_add (d d' : ℓ × σ →₀ ℕ) (l : ℓ) :
    laneMass w (d + d') l = laneMass w d l + laneMass w d' l := by
  simp [laneMass, mul_add, Finset.sum_add_distrib]

lemma laneMass_nonneg (d : ℓ × σ →₀ ℕ) (l : ℓ) : 0 ≤ laneMass w d l := by
  unfold laneMass
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma blockMass_nonneg (d : ℓ × σ →₀ ℕ) : 0 ≤ blockMass e w d :=
  Finset.sum_nonneg fun _ _ => laneMass_nonneg ..

lemma laneMass_mono (h : d ≤ d') (l : ℓ) : laneMass w d l ≤ laneMass w d' l :=
  Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h _)) (Nat.cast_nonneg _)

lemma blockMass_mono (h : d ≤ d') : blockMass e w d ≤ blockMass e w d' :=
  Finset.sum_le_sum fun _ _ => laneMass_mono w h _

lemma laneMass_le_blockMass (d : ℓ × σ →₀ ℕ) (j : ι) :
    laneMass w d (e j) ≤ blockMass e w d :=
  Finset.single_le_sum (f := fun j => laneMass w d (e j))
    (fun _ _ => laneMass_nonneg ..) (Finset.mem_univ j)

end Mass

section Pump

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (e) (M : σ → Matrix ι ι R)

/-- Variable change: column of variables ↦ matrix × column. -/
def pump : MvPolynomial (ℓ × σ) R →ₐ[R] MvPolynomial (ℓ × σ) R :=
  bind₁ fun (l, i) =>
    Function.extend e (fun j => ∑ k, C (M i j k) * X (e k, i)) (fun l => X (l, i)) l

@[simp] lemma pump_C (a : R) : pump e M (C a) = C a := bind₁_C_right _ _

lemma pump_X (j : ι) (i : σ) :
    pump e M (X (e j, i)) = ∑ k, C (M i j k) * X (e k, i) := by
  simp only [pump, bind₁_X_right, e.injective.extend_apply]

lemma pump_X_off {l : ℓ} (hl : l ∉ Set.range e) (i : σ) :
    pump e M (X (l, i)) = X (l, i) := by
  rw [pump, bind₁_X_right]
  exact Function.extend_apply' _ _ _ hl

lemma pump_one [DecidableEq ι] (f : MvPolynomial (ℓ × σ) R) : pump e 1 f = f := by
  refine DFunLike.congr_fun (g := AlgHom.id R _) (algHom_ext ?_) f
  rintro ⟨l, i⟩
  rw [AlgHom.id_apply]
  by_cases h : l ∈ Set.range e
  · obtain ⟨j, rfl⟩ := h
    simp [pump_X, Matrix.one_apply]
  · rw [pump_X_off _ _ h]

lemma pump_pump (N : σ → Matrix ι ι R) (f : MvPolynomial (ℓ × σ) R) :
    pump e N (pump e M f) = pump e (M * N) f := by
  refine DFunLike.congr_fun (f := (pump e N).comp (pump e M)) (algHom_ext ?_) f
  rintro ⟨l, i⟩
  rw [AlgHom.comp_apply]
  by_cases h : l ∈ Set.range e
  · obtain ⟨j, rfl⟩ := h
    simp only [pump_X, map_sum, map_mul, pump_C, Pi.mul_apply, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · simp only [pump_X_off _ _ h]

lemma map_pump (φ : R →+* S) (f : MvPolynomial (ℓ × σ) R) :
    map φ (pump e M f) = pump e (fun i => (M i).map φ) (map φ f) := by
  refine DFunLike.congr_fun (f := (map φ).comp (pump e M).toRingHom)
    (g := (pump e (fun i => (M i).map φ)).toRingHom.comp (map φ)) (ringHom_ext ?_ ?_) f
  · simp
  · rintro ⟨l, i⟩
    by_cases h : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := h
      simp [pump_X]
    · simp [pump_X_off _ _ h]

/-- Support principle: any additive relation holding along matrix edges. -/
lemma mem_support_pump_rel
    (r : (ℓ × σ →₀ ℕ) → (ℓ × σ →₀ ℕ) → Prop)
    (hrefl : ∀ d, r d d)
    (hadd : ∀ {a b c d}, r a b → r c d → r (a + c) (b + d))
    (hedge : ∀ i j k, M i j k ≠ 0 →
      r (Finsupp.single (e j, i) 1) (Finsupp.single (e k, i) 1))
    {f} (h : d ∈ (pump e M f).support) :
    ∃ d' ∈ f.support, r d' d := by
  have he : pump e M = bind₁ (fun x => pump e M (X x)) :=
    algHom_ext fun x => by rw [bind₁_X_right]
  rw [he] at h
  refine mem_support_bind₁_rel r (hrefl _) hadd ?_ h
  rintro ⟨l, i⟩ g hg
  by_cases hl : l ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hl
    rw [pump_X] at hg
    obtain ⟨k, -, hk⟩ := mem_support_sum hg
    have hne : M i j k ≠ 0 := by intro hz; simp [hz] at hk
    rw [C_mul_X_eq_monomial] at hk
    rw [eq_of_mem_support_monomial hk]
    exact hedge _ _ _ hne
  · rw [pump_X_off _ _ hl] at hg
    rw [eq_single_of_mem_support_X hg]
    exact hrefl _

variable {e M}

lemma mem_support_pump {f} (h : d ∈ (pump e M f).support) :
    ∃ d' ∈ f.support, SameGrade e d' d :=
  mem_support_pump_rel e M _ (SameGrade.refl e) SameGrade.add
    (fun _ _ _ _ => SameGrade.single ..) h

lemma sameGrade_of_pump_monomial {a : R}
    (h : coeff d' (pump e M (monomial d a)) ≠ 0) : SameGrade e d d' := by
  obtain ⟨_, hg, hgr⟩ := mem_support_pump (mem_support_iff.mpr h)
  exact eq_of_mem_support_monomial hg ▸ hgr

variable (e M)

lemma coeff_pump (f : MvPolynomial (ℓ × σ) R) (d : ℓ × σ →₀ ℕ) :
    coeff d (pump e M f) =
      ∑ c ∈ f.support, coeff c f * coeff d (pump e M (monomial c 1)) := by
  conv_lhs => rw [f.as_sum, map_sum, coeff_sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← coeff_C_mul_apply, ← pump_C e M (coeff c f), ← map_mul, C_mul_monomial, mul_one]

end Pump

end OAI.NumberTheory.Transcendence.CurvePeriods
