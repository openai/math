module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Growth

/-!
# Including more variables

Via Mathlib extension along a domain embedding; also cf.
`MumfordTate.Laurent.Basic` on univariate mesh expansion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open Function HahnSeries

section Basic

variable {I J L K : Type*}
variable (φ : I ↪ J)

section

variable {A : Type*} [AddMonoid A]

/-- Extend by zero. -/
def pad : (I → A) →+ (J → A) where
  toFun a := extend φ a 0
  map_zero' := extend_zero _
  map_add' a b := by simpa using extend_add φ a b 0 0

@[simp] theorem pad_apply (a : I → A) (i) : pad φ a (φ i) = a i :=
  φ.injective.extend_apply _ _ _

@[simp] theorem pad_comp (a : I → A) : pad φ a ∘ φ = a :=
  funext (pad_apply φ a)

theorem pad_off (a : I → A) {j} (hj : j ∉ Set.range φ) : pad φ a j = 0 :=
  extend_apply' _ _ _ hj

theorem pad_injective : Injective (pad (A := A) φ) :=
  LeftInverse.injective (g := fun a => a ∘ φ) (pad_comp φ)

@[simp] theorem pad_le [Preorder A] (a b : I → A) : pad φ a ≤ pad φ b ↔ a ≤ b := by
  refine ⟨fun h i => by simpa using h (φ i), fun h j => ?_⟩
  by_cases hj : j ∈ Set.range φ
  · obtain ⟨i,rfl⟩ := hj
    simpa using h i
  · rw [pad_off _ _ hj, pad_off _ _ hj]

@[simp] theorem pad_nonneg [Preorder A] (a : I → A) : 0 ≤ pad φ a ↔ 0 ≤ a := by
  simpa using pad_le φ 0 a

end

variable [CommRing K]

def rename : Puiseux I K →+* Puiseux J K :=
  embDomainRingHom (pad φ) (pad_injective φ) (pad_le φ)

variable (f : Puiseux I K)

@[simp] theorem coeff_rename (a) : (rename φ f).coeff (pad φ a) = f.coeff a := by
  rw [rename, embDomainRingHom_apply]
  exact embDomain_coeff

theorem coeff_rename_off {d} (hd : d ∉ Set.range (pad φ)) : (rename φ f).coeff d = 0 := by
  apply embDomain_of_notMem_range
  exact hd

theorem rename_injective : Injective (rename (K := K) φ) := embDomain_injective

@[simp] theorem rename_single (a) (r : K) : rename φ (single a r) = single (pad φ a) r :=
  embDomain_single

@[simp] theorem rename_C (r : K) : rename φ (C r) = C r :=
  embDomainRingHom_C

theorem support_rename : (rename φ f).support = (pad φ) '' f.support :=
  subset_antisymm support_embDomain_subset (by
    rintro _ ⟨a,ha,rfl⟩
    simpa using ha)

variable {X Y : Type*} (M : Matrix X Y (Puiseux I K))

@[simp] theorem coeffM_rename (a) : coeffM (M.map (rename φ)) (pad φ a) = coeffM M a :=
  Matrix.ext fun _ _ => coeff_rename ..

theorem coeffM_rename_off {d} (hd : d ∉ Set.range (pad φ)) :
    coeffM (M.map (rename φ)) d = 0 :=
  Matrix.ext fun _ _ => coeff_rename_off _ _ hd

@[simp] theorem pad_refl {A : Type*} [AddMonoid A] (a : I → A) : pad (.refl I) a = a :=
  pad_comp (.refl I) _

theorem pad_trans {A : Type*} [AddMonoid A] (ψ : J ↪ L) (a : I → A) :
    pad (φ.trans ψ) a = pad ψ (pad φ a) := by
  ext l
  by_cases hl : l ∈ Set.range (φ.trans ψ)
  · obtain ⟨i,rfl⟩ := hl
    rw [pad_apply]
    change _ = pad ψ (pad φ a) (ψ (φ i))
    rw [pad_apply, pad_apply]
  rw [pad_off _ _ hl]
  by_cases h : l ∈ Set.range ψ
  · obtain ⟨j,rfl⟩ := h
    rw [pad_apply, pad_off]
    rintro ⟨i,rfl⟩
    exact hl ⟨i,rfl⟩
  · rw [pad_off _ _ h]

@[simp] theorem rename_refl : rename (.refl I) f = f := by
  ext a
  simpa only [pad_refl] using coeff_rename (.refl I) f a

theorem rename_trans (ψ : J ↪ L) :
    rename (φ.trans ψ) f = rename ψ (rename φ f) := by
  ext d
  by_cases hd : d ∈ Set.range (pad (φ.trans ψ))
  · obtain ⟨i,rfl⟩ := hd
    rw [coeff_rename, pad_trans, coeff_rename, coeff_rename]
  rw [coeff_rename_off _ _ hd]
  symm
  by_contra h
  rw [← Ne.eq_def, ← HahnSeries.mem_support, support_rename, support_rename] at h
  obtain ⟨_,⟨a,-,rfl⟩,rfl⟩ := h
  exact hd ⟨a,pad_trans ..⟩

variable [Fintype I] [Fintype J]

theorem mon_pad {A : Type*} [DivisionCommMonoid A] (z : J → A) (a) :
    mon z (pad φ a) = mon (z ∘ φ) a :=
  (Fintype.prod_of_injective φ φ.injective _ _
    (fun _ hj => by rw [pad_off _ _ hj, zpow_zero])
    (fun _ => by rw [pad_apply]; rfl)).symm

variable {W : Type*} [NormedField W] (σ : K →+* W) (z : J → W)

@[simp] theorem term_rename (a) : term σ z (rename φ f) (pad φ a) = term σ (z ∘ φ) f a := by
  rw [term, coeff_rename, mon_pad]
  rfl

omit [Fintype I] in
theorem term_rename_off {d} (hd : d ∉ Set.range (pad φ)) : term σ z (rename φ f) d = 0 := by
  rw [term, coeff_rename_off _ _ hd, map_zero, zero_mul]

theorem eval_rename : eval σ z (rename φ f) = eval σ (z ∘ φ) f := by
  unfold eval
  rw [← (pad_injective φ).tsum_eq]
  · simp only [term_rename]
  · exact fun d hd => by_contra fun h => hd (term_rename_off _ _ _ _ h)

theorem absolute_rename :
    Absolute σ z (rename φ f) ↔ Absolute σ (z ∘ φ) f := by
  have H : Summable (fun i => ‖term σ z (rename φ f) i‖) ↔
      Summable (fun i => ‖term σ (z ∘ φ) f i‖) := by
    rw [← (pad_injective φ).summable_iff]
    · simp only [Function.comp_def, term_rename]
    · exact fun _ hd => by rw [term_rename_off _ _ _ _ hd, norm_zero]
  constructor
  · intro h
    refine ⟨fun i hi j hj => ?_, H.mp h.summable⟩
    simpa using h.regular (pad φ i) (by simpa using hi) (φ j) hj
  · intro h
    refine ⟨fun d hd j hj => ?_, H.mpr h.summable⟩
    rw [support_rename] at hd
    obtain ⟨a,ha,rfl⟩ := hd
    by_cases h' : j ∈ Set.range φ
    · obtain ⟨j,rfl⟩ := h'
      rw [pad_apply]
      exact h.regular a ha j hj
    · rw [pad_off _ _ h']

theorem evalM_rename : evalM σ z (M.map (rename φ)) = evalM σ (z ∘ φ) M :=
  Matrix.ext fun _ _ => eval_rename ..

theorem absoluteM_rename :
    AbsoluteM σ z (M.map (rename φ)) ↔ AbsoluteM σ (z ∘ φ) M :=
  forall₂_congr fun _ _ => absolute_rename ..

end Basic

open Arith

variable {I J K X Y : Type} [Field K] (φ : I ↪ J)
variable {M : Matrix X Y (Puiseux I K)} {m : I → ℤ}

theorem Pole.rename (hp : Pole m M) : Pole (pad φ m) (M.map (rename φ)) := by
  rw [pole_iff] at *
  intro x y d hd
  rw [Matrix.map_apply, support_rename] at hd
  obtain ⟨a,ha,rfl⟩ := hd
  rw [← map_add, pad_nonneg]
  exact hp x y a ha

section

variable [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
variable {e : J → ℕ+} {v : Option Nat.Primes}
variable {σ : K →+* completedAt v} {b : ℝ} {h : J → ℝ}

theorem depth_pad (a) :
    depth e h (pad φ a) = depth (e ∘ φ) (h ∘ φ) a :=
  (Fintype.sum_of_injective φ φ.injective _ _
    (fun _ hj => by rw [pad_off _ _ hj]; simp)
    (fun _ => by rw [pad_apply]; rfl)).symm

theorem Guard.rename (hM : Guard (e ∘ φ) m v σ b (h ∘ φ) M) :
    Guard e (pad φ m) v σ b h (M.map (rename φ)) := by
  intro d
  by_cases hd : d ∈ Set.range (pad φ)
  · obtain ⟨a,rfl⟩ := hd
    rw [coeffM_rename, ← map_add, depth_pad]
    exact hM a
  rw [coeffM_rename_off _ _ hd]
  simpa using (Real.exp_pos _).le

theorem Bulk.rename (hM : Bulk (e ∘ φ) m v σ b (h ∘ φ) M) :
    Bulk e (pad φ m) v σ b h (M.map (rename φ)) := by
  refine ⟨fun i => (fiberCost_le_iff ..).mpr (Guard.rename φ hM.guard i), fun hv s => ?_⟩
  rw [← Finset.sum_preimage (pad φ) s (pad_injective φ).injOn]
  · simp only [fiberCost, coeffM_rename, ← map_add, depth_pad]
    exact hM.range hv _
  · intro d _ hd
    simp [fiberCost, coeffM_rename_off _ _ hd]

end

variable [NumberField K]

variable {d : I → ℕ+}

/-- Extend budget by zero (for use when mesh agrees on the old variables). -/
def GrowthBudget.rename (e : J → ℕ+) (s : GrowthBudget K d) : GrowthBudget K e where
  m := pad φ s.m
  b := s.b
  h v σ := pad φ (s.h v σ)
  m_nonneg := (pad_nonneg ..).mpr s.m_nonneg
  b_nonneg := s.b_nonneg
  h_nonneg v σ := (pad_nonneg ..).mpr (s.h_nonneg v σ)
  b_summable := s.b_summable
  h_summable j := by
    by_cases hj : j ∈ Set.range φ
    · obtain ⟨i,rfl⟩ := hj
      simpa using s.h_summable i
    · simp [pad_off _ _ hj]

variable (e : J → ℕ+) (s : GrowthBudget K d)

@[simp] theorem GrowthBudget.rename_m : (s.rename φ e).m = pad φ s.m := rfl
@[simp] theorem GrowthBudget.rename_b : (s.rename φ e).b = s.b := rfl
@[simp] theorem GrowthBudget.rename_h (v σ) : (s.rename φ e).h v σ = pad φ (s.h v σ) := rfl

variable [Fintype I] [Fintype J] [Fintype X] [Fintype Y] {e s}

theorem GrowthBudget.Holds.rename (he : e ∘ φ = d) (hM : s.Holds M) :
    (s.rename φ e).Holds (M.map (Puiseux.rename φ)) := by
  refine ⟨hM.pole.rename φ, fun v σ => Guard.rename φ ?_⟩
  subst d
  simpa using hM.guard v σ

theorem GrowthBudget.Full.rename (he : e ∘ φ = d) (hM : s.Full M) :
    (s.rename φ e).Full (M.map (Puiseux.rename φ)) := by
  refine ⟨hM.pole.rename φ, fun v σ => Bulk.rename φ ?_⟩
  subst d
  simpa using hM.bulk v σ

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
