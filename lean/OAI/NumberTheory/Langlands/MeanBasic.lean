module

public import OAI.NumberTheory.Langlands.HasBound

/-!
# Means

Finitely additive expectations on bounded real functions. No measurable
structure; every bounded function is integrable.

We totalize as linear forms on all functions, required to be positive
and normalized only on bounded functions. Thus linearity is unconditional,
even for constructions using arbitrary totalized functions; monotonicity
requires boundedness. Existence results via extension of linear forms
from the subspace of bounded functions will be in other files.

Use `μ f`, `μ.mono hf hg h`, and for lambda expressions e.g. `μ.add`,
`μ.const_mul`, `μ.sum`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Finitely additive expectation. -/
structure Mean (α : Type*) extends (α → ℝ) →ₗ[ℝ] ℝ where
  const' (r : ℝ) : toFun (fun _ ↦ r) = r
  mono' {f g : α → ℝ} : HasBound f → HasBound g → (∀ x, f x ≤ g x) → toFun f ≤ toFun g

namespace Mean

variable {α β γ : Type*}

instance : FunLike (Mean α) (α → ℝ) ℝ where
  coe μ := μ.toLinearMap
  coe_injective := by
    rintro ⟨l, _, _⟩ ⟨l', _, _⟩ e
    obtain rfl : l = l' := DFunLike.coe_injective e
    rfl

instance : LinearMapClass (Mean α) ℝ (α → ℝ) ℝ where
  map_add μ := map_add μ.toLinearMap
  map_smulₛₗ μ := map_smul μ.toLinearMap

@[simp]
lemma coe_toLinearMap (μ : Mean α) : (μ.toLinearMap : (α → ℝ) → ℝ) = μ := rfl

@[ext]
lemma ext {μ ν : Mean α} (h : ∀ f, μ f = ν f) : μ = ν := DFunLike.ext _ _ h

section

variable (μ : Mean α)

lemma congr {f g : α → ℝ} (h : ∀ x, f x = g x) : μ f = μ g :=
  congrArg μ (funext h)

@[simp]
lemma const (r : ℝ) : μ (fun _ ↦ r) = r := μ.const' r

protected lemma add (f g : α → ℝ) : μ (fun x ↦ f x + g x) = μ f + μ g :=
  map_add μ f g

protected lemma sub (f g : α → ℝ) : μ (fun x ↦ f x - g x) = μ f - μ g :=
  map_sub μ f g

protected lemma neg (f : α → ℝ) : μ (fun x ↦ -f x) = -μ f := map_neg μ f

lemma const_mul (c : ℝ) (f : α → ℝ) : μ (fun x ↦ c * f x) = c * μ f :=
  map_smul μ c f

lemma mul_const (f : α → ℝ) (c : ℝ) : μ (fun x ↦ f x * c) = μ f * c := by
  simp only [mul_comm _ c, const_mul]

lemma div_const (f : α → ℝ) (c : ℝ) : μ (fun x ↦ f x / c) = μ f / c := by
  simp only [div_eq_mul_inv, mul_const]

protected lemma sum (s : Finset β) (f : β → α → ℝ) :
    μ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, μ (f i) := by
  rw [← map_sum]
  exact μ.congr (fun _ ↦ (Finset.sum_apply ..).symm)

variable {f g : α → ℝ} {c : ℝ}

lemma mono (hf : HasBound f) (hg : HasBound g) (h : ∀ x, f x ≤ g x) : μ f ≤ μ g :=
  μ.mono' hf hg h

lemma le_const (hf : HasBound f) (h : ∀ x, f x ≤ c) : μ f ≤ c :=
  (μ.mono hf (.const _) h).trans_eq (μ.const _)

lemma const_le (hf : HasBound f) (h : ∀ x, c ≤ f x) : c ≤ μ f :=
  (μ.const _).symm.trans_le (μ.mono (.const _) hf h)

lemma nonneg (hf : HasBound f) (h : ∀ x, 0 ≤ f x) : 0 ≤ μ f := μ.const_le hf h

lemma abs_le_mean_abs (hf : HasBound f) : |μ f| ≤ μ (fun x ↦ |f x|) := by
  rw [abs_le', ← μ.neg]
  exact ⟨μ.mono hf hf.abs (fun _ ↦ le_abs_self _), μ.mono hf.neg hf.abs (fun _ ↦ neg_le_abs _)⟩

lemma abs_le (h : ∀ x, |f x| ≤ c) : |μ f| ≤ c :=
  (μ.abs_le_mean_abs (.of_abs_le h)).trans
    (μ.le_const (HasBound.of_abs_le h).abs h)

lemma abs_sub_le (h : ∀ x, |f x - g x| ≤ c) : |μ f - μ g| ≤ c := by
  rw [← μ.sub]
  exact μ.abs_le h

lemma dist_le (h : ∀ x, dist (f x) (g x) ≤ c) : dist (μ f) (μ g) ≤ c := μ.abs_sub_le h

include μ in
lemma nonempty : Nonempty α := by
  by_contra h
  have : IsEmpty α := not_nonempty_iff.mp h
  exact zero_ne_one ((μ.const 0).symm.trans ((μ.congr (fun x ↦ isEmptyElim x)).trans (μ.const 1)))

end

lemma _root_.OAI.NumberTheory.Langlands.HasBound.mean {f : α → ℝ} (hf : HasBound f) (k : β → Mean α) :
    HasBound (fun b ↦ k b f) := by
  obtain ⟨_, h⟩ := hf.abs_le
  exact .of_abs_le (fun b ↦ (k b).abs_le h)

/-- Point mass. -/
def dirac (a : α) : Mean α where
  toFun f := f a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  const' _ := rfl
  mono' _ _ h := h a

@[simp]
lemma dirac_apply (a : α) (f : α → ℝ) : dirac a f = f a := rfl

instance [Nonempty α] : Nonempty (Mean α) := Nonempty.map dirac ‹_›

/-- Kleisli composition. -/
def bind (μ : Mean α) (k : α → Mean β) : Mean β where
  toFun f := μ (fun a ↦ k a f)
  map_add' _ _ := by simp only [map_add, Mean.add]
  map_smul' _ _ := by simp only [map_smul, smul_eq_mul, const_mul, RingHom.id_apply]
  const' _ := by simp only [const]
  mono' hf hg h := μ.mono (hf.mean _) (hg.mean _) (fun a ↦ (k a).mono hf hg h)

@[simp]
lemma bind_apply (μ : Mean α) (k : α → Mean β) (f : β → ℝ) :
    μ.bind k f = μ (fun a ↦ k a f) := rfl

@[simp]
lemma bind_dirac (μ : Mean α) : μ.bind dirac = μ := rfl

@[simp]
lemma dirac_bind (a : α) (k : α → Mean β) : (dirac a).bind k = k a := rfl

lemma bind_assoc (μ : Mean α) (k : α → Mean β) (l : β → Mean γ) :
    (μ.bind k).bind l = μ.bind (fun a ↦ (k a).bind l) := rfl

/-- Pushforward. -/
def map (μ : Mean α) (f : α → β) : Mean β :=
  μ.bind (fun a ↦ dirac (f a))

@[simp]
lemma map_apply (μ : Mean α) (f : α → β) (g : β → ℝ) :
    μ.map f g = μ (fun a ↦ g (f a)) := rfl

@[simp]
lemma map_id (μ : Mean α) : μ.map id = μ := rfl

lemma map_map (μ : Mean α) (f : α → β) (g : β → γ) :
    (μ.map f).map g = μ.map (g ∘ f) := rfl

/-- Finite expectation. -/
def finset (s : Finset α) (p : α → ℝ) (hp : ∀ x ∈ s, 0 ≤ p x) (hs : ∑ x ∈ s, p x = 1) :
    Mean α where
  toFun f := ∑ x ∈ s, p x * f x
  map_add' _ _ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm _ c]
  const' c := by simp only [← Finset.sum_mul, hs, one_mul]
  mono' _ _ h := Finset.sum_le_sum (fun x hx ↦ mul_le_mul_of_nonneg_left (h x) (hp x hx))

@[simp]
lemma finset_apply (s : Finset α) (p : α → ℝ) (hp hs) (f : α → ℝ) :
    finset s p hp hs f = ∑ x ∈ s, p x * f x := rfl

/-- Binary mixture; mass `t` on `ν`. -/
def mix (μ ν : Mean α) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : Mean α where
  toFun f := (1 - t) * μ f + t * ν f
  map_add' _ _ := by simp only [map_add, mul_add]; exact add_add_add_comm ..
  map_smul' c f := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_add, mul_left_comm _ c]
  const' c := by simp only [const, ← add_mul, sub_add_cancel, one_mul]
  mono' hf hg h := add_le_add
    (mul_le_mul_of_nonneg_left (μ.mono hf hg h) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (ν.mono hf hg h) ht.1)

@[simp]
lemma mix_apply (μ ν : Mean α) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (f : α → ℝ) :
    μ.mix ν ht f = (1 - t) * μ f + t * ν f := rfl

open Set

/-- The mass of a set. -/
def mass (μ : Mean α) (s : Set α) : ℝ := μ (s.indicator fun _ ↦ 1)

/-- A tight mean. This does not imply countable additivity, even if restricted
to Borel sets. -/
def Tight [TopologicalSpace α] (μ : Mean α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set α, IsCompact K ∧ 1 - ε < μ.mass K

end Mean

end OAI.NumberTheory.Langlands
