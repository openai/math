module

public import OAI.NumberTheory.Transcendence.Eff.GaloisSpec
public import OAI.NumberTheory.Transcendence.Eff.Nonuniform
public import OAI.NumberTheory.Transcendence.Eff.Arithmetic
public import OAI.NumberTheory.Transcendence.Eff.Finsets

/-!
# Basic effective arithmetic of number fields

Assumes orbit computation for qbar.
-/

@[expose] public section
noncomputable section

open IntermediateField

namespace OAI.NumberTheory.Transcendence.Effective


variable (K : IntermediateField ℚ ℂ)

lemma genField_le (l : List qbar) :
    genField l ≤ K ↔ ∀ x ∈ l, (x : ℂ) ∈ K := by
  rw [genField, adjoin_le_iff, Set.image_subset_iff]
  rfl

lemma mem_genField (l : List qbar) {x : qbar} (hx : x ∈ l) : (x : ℂ) ∈ genField l :=
  (genField_le _ l).mp le_rfl x hx

lemma genField_eq (l : List qbar) :
    genField l = (adjoin ℚ {x | x ∈ l}).map qbar.val := by
  rw [adjoin_map]; rfl

instance numberField_genField (l : List qbar) : NumberField (genField l) := by
  have := l.finite_toSet.to_subtype
  have : FiniteDimensional ℚ (adjoin ℚ {x | x ∈ l}) :=
    finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have := NumberField.of_module_finite ℚ (adjoin ℚ {x | x ∈ l})
  rw [genField_eq]
  infer_instance

lemma exists_genField [NumberField K] : ∃ l, K = genField l := by
  obtain ⟨x,h⟩ := Field.exists_primitive_element ℚ K
  use [inclQbar K x]
  rw [genField, show (Subtype.val : qbar → ℂ) '' {y | y ∈ [inclQbar K x]} =
    K.val '' {x} by simp, ← adjoin_map, h]
  ext y
  exact ⟨fun hy => ⟨⟨y,hy⟩, trivial, rfl⟩, by rintro ⟨z,-,rfl⟩; exact z.2⟩

lemma genField_nil : genField [] = ⊥ := by simp [genField]

lemma genField_append (l m) :
    genField (l ++ m) = genField l ⊔ genField m := by
  apply eq_of_forall_ge_iff
  simp only [sup_le_iff, genField_le, List.mem_append, or_imp, forall_and, iff_self, implies_true]

lemma coeffField_le (l : Option (List qbar)) : coeffField l ≤ qbar := by
  cases l with
  | none => exact le_rfl
  | some l => exact nf_le_qbar (genField l)

lemma mem_GK_genField (l : List qbar) (σ : GQ) :
    σ ∈ GK (genField l) ↔ l.map σ = l := by
  rw [genField_eq, GK_map, IntermediateField.mem_fixingSubgroup_iff,
    show l.map σ = l ↔ ∀ a ∈ l, σ a = a by simpa using List.map_eq_map_iff (g := id) (f := σ) (l := l)]
  refine ⟨fun h a ha => h a (subset_adjoin ℚ _ ha), fun h a ha => ?_⟩
  induction ha using adjoin_induction with
  | mem => exact h _ ‹_›
  | algebraMap => exact σ.commutes _
  | add _ _ _ _ ih ih' => rw [map_add, ih, ih']
  | mul _ _ _ _ ih ih' => rw [map_mul, ih, ih']
  | inv _ _ ih => rw [map_inv₀, ih]

lemma can_nfData_iff [EnumQbar] : Can (nfData K) ↔ NumberField K := by
  rw [nfData, can_eFind_iff]
  constructor
  · rintro ⟨l,rfl,_⟩
    exact numberField_genField l
  · intro h
    obtain ⟨l,h⟩ := exists_genField K
    exact ⟨l,h,Can.of_enumerate (by eff) l⟩

lemma can_nfData [EnumQbar] [NumberField K] : Can (nfData K) :=
  (can_nfData_iff K).mpr inferInstance

@[effect] lemma can_nfData_genField :
    Can (INPUT l, nfData (genField l)) := by
  eff_intro l
  eff_use l
  · eff
  · rfl

@[effect] lemma can_nfData_bot : Can (nfData ⊥) := by
  rw [← genField_nil]
  eff

@[effect] lemma can_nfData_sup :
    Can (ALL K L, nfData K ⟶ₑ nfData L ⟶ₑ nfData (K ⊔ L)) := by
  eff_intro K L hK hL
  eff_obtain l hl := hK
  eff_obtain m hm := hL
  rw [hl, hm, ← genField_append]
  eff

@[effect] lemma can_coeffData_qbar : Can (coeffData qbar) := by
  eff_use none
  · eff
  · rfl

@[effect] lemma can_coeffData :
    Can (ALL K, nfData K ⟶ₑ coeffData K) := by
  eff_intro K hK
  eff_obtain l hl := hK
  eff_use some l
  · eff
  · exact hl

section Orbit
variable [GQOrbit]

lemma can_GK_orbit : Can (ALL K, nfData K ⟶ₑ INPUT l : List qbar,
    FIND s : Finset (List qbar), ∀ t, t ∈ s ↔ ∃ σ : GK K, l.map σ.val = t) := by
  classical
  eff_intro K hK l
  eff_obtain k hk := hK
  eff_obtain s hs := GQOrbit.orbit (k ++ l)
  · eff
  eff_use (s.filter fun t => t.take k.length = k).image (fun t => t.drop k.length)
  · eff
  subst K
  intro t
  simp only [Finset.mem_image, Finset.mem_filter, hs]
  have take (σ : GQ) : ((k ++ l).map σ).take k.length = k.map σ := by simp
  have drop (σ : GQ) : ((k ++ l).map σ).drop k.length = l.map σ := by simp
  constructor
  · rintro ⟨-, ⟨⟨σ, rfl⟩, h⟩, rfl⟩
    rw [take, ← mem_GK_genField] at h
    exact ⟨⟨σ, h⟩, (drop σ).symm⟩
  · rintro ⟨⟨σ,h⟩, rfl⟩
    exact ⟨_, ⟨⟨σ, rfl⟩, (take σ).trans ((mem_GK_genField k σ).mp h)⟩, drop σ⟩

lemma can_nf_mem : Can (ALL K, nfData K ⟶ₑ INPUT x : qbar, getE ((x : ℂ) ∈ K)) := by
  eff_intro K _ x
  eff_obtain s hs := can_GK_orbit K [x]
  · eff
  · eff
  eff_via ∀ t ∈ s, t = [x]
  · eff
  · simp [hs, ← forall_GK_apply_eq_iff]

@[effect] lemma can_coeff_mem : Can (ALL K, coeffData K ⟶ₑ
    ALL x : ℂ, exactC x ⟶ₑ getE (x ∈ K)) := by
  eff_intro K hK x hx
  eff_obtain z hz := hx
  let y := decodeComplex z
  eff_have : getE y
  · eff_change exactC (decodeComplex z)
    rw [hz]; eff
  eff_obtain l hl := hK
  eff_destruct! l with [] [k]
  · eff_true
    rw [hl, ← hz]
    exact (decodeComplex z).property
  · rw [hl, ← hz]
    eff_apply can_nf_mem (genField k) y <;> eff

end Orbit

/-! ## Operations and enumeration -/

@[effect] lemma can_exactC_coe :
    Can (ALL (K : IntermediateField ℚ ℂ), INPUT x : K, exactC x) := by
  eff_intro K x
  eff_change getE x
  eff

@[effect] lemma can_coeff_mk :
    Can (ALL (K : IntermediateField ℚ ℂ) (x : ℂ) (hx : x ∈ K),
      exactC x ⟶ₑ getE (⟨x,hx⟩ : K)) := by
  eff_intro K x hx _
  eff_change exactC x
  eff

lemma can_exactC_qbar :
    Can (ALL x : ℂ, exactC x ⟶ₑ FIND y : qbar, (y : ℂ) = x) := by
  eff_intro x hx
  eff_obtain z hz := hx
  eff_use decodeComplex z
  · eff_change exactC _
    eff_use z
    · eff
    · rfl
  · exact hz

@[effect] lemma can_fieldOps_intermediate [EnumQbar] :
    Can (ALL (K : IntermediateField ℚ ℂ), fieldOps K ∧ₑ decEqE K) := by
  eff_intro K
  eff_split
  · unfold fieldOps ringOps semiringOps addOps mulOps
    repeat' eff_split
    · eff_change getE (0 : qbar)
      eff
    · eff_intro x y
      eff_obtain a ha := can_exactC_qbar x
      · eff
      eff_obtain b hb := can_exactC_qbar y
      · eff
      eff_change exactC ((x : ℂ) + y)
      rw [← ha, ← hb]
      eff_change getE (a + b)
      eff
    · eff_change getE (1 : qbar)
      eff
    · eff_intro x y
      eff_obtain a ha := can_exactC_qbar x
      · eff
      eff_obtain b hb := can_exactC_qbar y
      · eff
      eff_change exactC ((x : ℂ) * y)
      rw [← ha, ← hb]
      eff_change getE (a * b)
      eff
    · eff_intro x
      eff_obtain a ha := can_exactC_qbar x
      · eff
      eff_change exactC (-(x : ℂ))
      rw [← ha]
      eff_change getE (-a)
      eff
    · eff_intro x
      eff_obtain a ha := can_exactC_qbar x
      · eff
      eff_change exactC (x : ℂ)⁻¹
      rw [← ha]
      eff_change getE a⁻¹
      eff
  · eff_intro x y
    eff_obtain a ha := can_exactC_qbar x
    · eff
    eff_obtain b hb := can_exactC_qbar y
    · eff
    eff_via a = b
    · eff
    · rw [Subtype.ext_iff, Subtype.ext_iff, ha, hb]

@[effect] lemma can_enumerate_coeff [GQOrbit] :
    Can (ALL K, coeffData K ⟶ₑ enumerate K) := by
  eff_intro K hK
  eff_obtain l hl := hK
  have h : K ≤ qbar := hl ▸ coeffField_le l
  eff_apply can_enum_surj {x : qbar // (x : ℂ) ∈ K} K (fun x => ⟨x.val, x.property⟩)
  · exact fun x => ⟨⟨⟨x,h x.property⟩,x.property⟩, rfl⟩
  · eff
  · eff

@[effect] lemma can_inclQbar :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K],
      INPUT x : K, getE (inclQbar K x)) := by
  eff_intro K _ x
  eff_change getE x
  eff

@[effect] lemma can_coeff_inclusion :
    Can (ALL (K L : IntermediateField ℚ ℂ) (h : K ≤ L),
      INPUT x, getE (inclusion h x)) := by
  eff_intro K L h x
  eff_change getE x
  eff

end OAI.NumberTheory.Transcendence.Effective
