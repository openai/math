module

public import OAI.NumberTheory.Langlands.PeriodRegular

/-!
# Coefficient extraction and descent in a base change

Contracting against linear functionals on the extension field detects
membership in the base change of a subspace. We include Galois descent for
subspaces in this language.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.TensorBase

open Module Filter
open scoped TensorProduct

variable {k E V W : Type} [Field k] [Field E] [Algebra k E]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Coefficient in a scalar extension. -/
def coeff (L : Dual k E) : E ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap.comp (L.rTensor V)

@[simp] theorem coeff_tmul (L : Dual k E) (e : E) (v : V) :
    coeff L (e ⊗ₜ[k] v) = L e • v := rfl

theorem coeff_naturality (L : Dual k E) (f : V →ₗ[k] W) (x : E ⊗[k] V) :
    coeff L (f.baseChange E x) = f (coeff L x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, h, h']
  | tmul _ _ => simp only [LinearMap.baseChange_tmul, coeff_tmul, map_smul]

theorem eventually_sum_coeff {ι : Type} (b : Basis ι k E) (x : E ⊗[k] V) :
    ∀ᶠ s : Finset ι in atTop, ∑ i ∈ s, b i ⊗ₜ[k] coeff (b.coord i) x = x := by
  classical
  induction x using TensorProduct.inductionOn with
  | add _ _ h h' =>
    filter_upwards [h, h'] with s hs hs'
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hs, hs']
  | tmul e v =>
    refine eventually_atTop.mpr ⟨(b.repr e).support, fun s hs => ?_⟩
    simp only [coeff_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
    have h := b.linearCombination_repr e
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs (fun i a => a • b i)
      (fun _ _ => zero_smul _ _)] at h
    exact congrArg (· ⊗ₜ[k] v) h

theorem tmul_mem_baseChange (e : E) {P : Submodule k V} {v : V} (hv : v ∈ P) :
    e ⊗ₜ[k] v ∈ P.baseChange E :=
  ⟨e ⊗ₜ[k] ⟨v, hv⟩, rfl⟩

theorem mem_baseChange {P : Submodule k V} {x : E ⊗[k] V} :
    x ∈ P.baseChange E ↔ ∀ L, coeff L x ∈ P := by
  constructor
  · rintro ⟨y, rfl⟩ L
    rw [coeff_naturality]
    exact Subtype.property _
  · intro h
    obtain ⟨s, hs⟩ := (eventually_sum_coeff (Free.chooseBasis k E) x).exists
    exact hs ▸ Submodule.sum_mem _ fun _ _ => tmul_mem_baseChange _ (h _)

theorem coeff_ext {x y : E ⊗[k] V} (h : ∀ L, coeff L x = coeff L y) : x = y := by
  let b := Free.chooseBasis k E
  obtain ⟨s, hx, hy⟩ := ((eventually_sum_coeff b x).and (eventually_sum_coeff b y)).exists
  simp_rw [h] at hx
  exact hx.symm.trans hy

theorem descends {G : Type} (σ : G → E →ₐ[k] E)
    (hf : ∀ a, (∀ g, σ g a = a) → ∃ c, algebraMap k E c = a)
    {S : Submodule E (E ⊗[k] V)}
    (hs : ∀ g, ∀ x ∈ S, (σ g).toLinearMap.rTensor V x ∈ S)
    {P : Submodule k V} (hp : ∀ v, (1 : E) ⊗ₜ[k] v ∈ S → v ∈ P) :
    S ≤ P.baseChange E := by
  -- Coefficient operators on the quotient by S.
  let f g := (σ g).toLinearMap.rTensor V
  let M := (E ⊗[k] V) ⧸ S
  let T (g : G) : M →ₗ[k] M :=
    (S.restrictScalars k).mapQ (S.restrictScalars k) (f g) (fun x hx => hs g x hx)
  have hT g a x : T g (a • x) = σ g a • T g x := by
    obtain ⟨x, rfl⟩ := S.mkQ_surjective x
    rw [← map_smul]
    change S.mkQ (f g _) = _ • S.mkQ (f g _)
    rw [← map_smul]
    congr 1
    induction x using TensorProduct.inductionOn with
    | add _ _ h h' => rw [smul_add, map_add, h, h', map_add, smul_add]
    | tmul _ _ => simp [f, TensorProduct.smul_tmul', smul_eq_mul]
  intro x hx
  refine mem_baseChange.mpr fun L => hp _ ?_
  obtain ⟨D, hD⟩ := PeriodAux.semiperiod_operator (fun g => σ g) T (fun (_ : Unit) _ => 1)
    hT (fun _ _ ha h => (smul_eq_zero.mp h).resolve_left ha) (by
      intro i j a b _ hb h
      obtain ⟨c, hc⟩ := hf (a / b) fun g => by
        rw [map_div₀, div_eq_div_iff (show σ g b ≠ 0 by simpa using hb) hb, mul_comm, mul_comm a]
        simpa using h g
      exact ⟨rfl, c, by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hb]⟩) (fun _ => L)
  have h (y : E ⊗[k] V) : D (S.mkQ y) = S.mkQ (1 ⊗ₜ[k] coeff L y) := by
    induction y using TensorProduct.inductionOn with
    | add _ _ h h' => rw [map_add, map_add, h, h', map_add, TensorProduct.tmul_add, map_add]
    | tmul e v =>
      rw [coeff_tmul, TensorProduct.tmul_smul, LinearMap.map_smul_of_tower]
      have := hD () (S.mkQ (1 ⊗ₜ[k] v)) (fun g => by
        change S.mkQ (f g _) = _
        simp [f]) e
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at this
      exact this
  rw [← Submodule.Quotient.mk_eq_zero]
  change S.mkQ _ = _
  have hz : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  rw [← h, hz, map_zero]

end OAI.NumberTheory.Langlands.TensorBase
