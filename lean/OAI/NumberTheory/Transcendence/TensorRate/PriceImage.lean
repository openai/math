module

public import OAI.NumberTheory.Transcendence.TensorRate.Powers
public import OAI.NumberTheory.Transcendence.TensorRate.LogApprox
public import OAI.NumberTheory.Transcendence.TensorRate.FullWidth

/-!
# Extending ordinary points by compact price slices

The two-object separation criterion for the compact slice of prices
of width one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K F E S : Type} [Field K] [Field F] [Field E]

lemma base_id (x : Obj K S) : Obj.base (RingHom.id K) x = x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl

lemma base_base (σ : K →+* F) (τ : F →+* E) (x : Obj K S) :
    Obj.base τ (Obj.base σ x) = Obj.base (τ.comp σ) x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl

lemma base_ne (σ : K →+* F) {x : Obj K S} (hx : x ≠ 0) : Obj.base σ x ≠ 0 :=
  mt (Obj.base_eq_zero σ x).mp hx

def Point.base (σ : K →+* F) (φ : Point F S) : Point K S :=
  ⟨fun x => φ (Obj.base σ x), {
    zero := by rw [map_zero,φ.2.zero]
    one := by rw [map_one,φ.2.one]
    nonneg := fun _ => φ.nonneg _
    res := fun h => φ.res (h.base σ)
    mul := fun _ _ => by rw [map_mul,Point.mul]
    direct := fun L t h => by
      change φ (Raw.of L (fun i => σ ((∑ j, t j) i))).obj = _
      rw [show (fun i => σ ((∑ j, t j) i)) = ∑ j, σ ∘ t j by ext; simp]
      exact φ.2.direct L _ (fun s j k x y hx hy => h s j k x y
        (by simpa using hx) (by simpa using hy))
  }⟩

-- As in TensorRate.Copy.UniformBounds (cf. PeriodRelations.P7.PBLineBase).
lemma not_nf_real_card (f : ℝ → F) (hf : Function.Injective f) : ¬ NumberField F := by
  intro h
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  exact not_countable hf.countable

/-- An infinite field which is not a number field. -/
lemma exists_big (K : Type) [Field K] :
    ∃ (F : Type) (_ : Field F) (_ : K →+* F), ¬ NumberField F ∧ Infinite F := by
  let F := FractionRing (MvPolynomial ℝ K)
  let f : ℝ → F := algebraMap (MvPolynomial ℝ K) F ∘ MvPolynomial.X
  have hf : Function.Injective f :=
    (IsFractionRing.injective _ _).comp MvPolynomial.X_injective
  exact ⟨F,_,algebraMap K F,not_nf_real_card f hf,Infinite.of_injective _ hf⟩

namespace Full

variable [Finite S]

/-- For nonzero x,y, width-one prices suffice. -/
lemma exchange {x y : Obj K S} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p : Price K S, p.width id = 1 → p.ρ x ≤ p.ρ y) :
    AsymptoticOrder {x} {y} := by
  apply AsymptoticOrder.of_prices _ _ (Set.finite_singleton x) (.singleton hx) (Set.finite_singleton y)
    (.singleton hy)
  intro p z' e
  obtain rfl : z' = x := e
  refine ⟨_,Set.mem_singleton _,?_⟩
  rcases (p.width_nonneg id).eq_or_lt with z | hw
  · rw [collapsed p z.symm,collapsed p z.symm]
  · have t := h _ (norm_width p hw)
    rw [Price.ρ_of _ hx,Price.ρ_of _ hy,
      Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)] at t
    rw [← norm_un p hw,← norm_un p hw y]
    exact mul_le_mul_of_nonneg_left t hw.le

lemma compact_prices : IsCompact {p : Price K S | p.width id = 1} := by
  refine (Price.compact (fun _ _ => 1)).of_isClosed_subset
    (isClosed_eq (Price.continuous_eval _) continuous_const) ?_
  exact fun p h a b => (p.d_width id a b).trans (le_of_eq h)

variable [Nonempty S]

lemma priced (σ : K →+* F) (φ : Point K S)
    (h : ∀ x y : Obj K S, x ≠ 0 → y ≠ 0 →
      AsymptoticOrder {Obj.base σ x} {Obj.base σ y} → φ x ≤ φ y) :
    ∃ p : Price F S, p.width id = 1 ∧ ∀ x, p.ρ (Obj.base σ x) = φ x := by
  let s := {p : Price F S | p.width id = 1}
  let : CompactSpace s := isCompact_iff_compactSpace.mp compact_prices
  let f (p : s) : Point K S := Point.base σ ⟨_, isPoint p.val p.prop⟩
  have cf : Continuous f := by
    apply Point.continuous_of
    intro x
    change Continuous (fun p : s => p.val.ρ (Obj.base σ x))
    by_cases z : Obj.base σ x = 0
    · simp [z]
      exact continuous_const
    simp_rw [Price.ρ_of _ z]
    exact continuous_const.rpow ((Price.continuous_eval _).comp continuous_subtype_val)
      fun _ => .inl (by norm_num)
  have hit : φ ∈ Set.range f := by
    refine LogApprox.detect φ _ (isCompact_range cf).isClosed ?_
    intro x y hx hy g
    exact h x y hx hy (exchange (base_ne σ hx) (base_ne σ hy)
      (fun p hp => g _ (Set.mem_range_self (⟨p,hp⟩ : s))))
  obtain ⟨p,rfl⟩ := hit
  exact ⟨_,p.prop,fun _ => rfl⟩

lemma priced_nf (σ : K →+* F) (nf : ¬ NumberField F) (φ : Point K S) :
    ∃ p : Price F S, p.width id = 1 ∧ ∀ x, p.ρ (Obj.base σ x) = φ x :=
  priced σ φ (fun _ _ _ hy => PowerComparison.compare σ nf φ hy)

lemma extension (σ : K →+* F) (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ φ : Point F S, ∀ x, φ (Obj.base σ x) = f x := by
  constructor
  · intro h
    obtain ⟨E,_,τ,nf,_⟩ := exists_big F
    obtain ⟨p,hp,hp'⟩ := priced_nf (τ.comp σ) nf (⟨f,h⟩ : Point K S)
    refine ⟨Point.base τ ⟨_, isPoint p hp⟩, fun x => ?_⟩
    change p.ρ (Obj.base τ _) = _
    rw [base_base]
    exact hp' x
  · rintro ⟨φ,hφ⟩
    rw [← funext hφ]
    exact (Point.base σ φ).prop

end Full

end OAI.NumberTheory.Transcendence.TensorRate
