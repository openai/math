module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Hilbert
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.PID


noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling

open Filter MvPolynomial
open scoped Topology nonZeroDivisors Arith.Local

variable {κ : Type}

@[expose] public section

structure SingleAlgebraicSample (K : Type) [Field K] where
  L : Type
  [field : Field L]
  [nf : NumberField L]
  [algebra : Algebra K L]
  z : L

attribute [instance] SingleAlgebraicSample.field SingleAlgebraicSample.nf SingleAlgebraicSample.algebra

variable {K : Type} [Field K]

abbrev SingleAlgebraicSample.ev (v : SingleAlgebraicSample K) : MvPolynomial Unit K →+* v.L :=
  (aeval (fun _ ↦ v.z)).toRingHom

/-- Unimodular tuple of coefficient polynomials. -/
def Unimod {R : Type} [CommRing R] (P : MvPolynomial κ R) : Prop :=
  Ideal.span (Set.range (fun d ↦ P.coeff d)) = ⊤

structure SingleSampleFilter [NumberField K] (u : Filter (SingleAlgebraicSample K)) : Prop where
  neBot : u.NeBot
  integral : ∀ᶠ v in u, IsIntegral ℤ v.z
  small : ∀ᶠ v in u, ∀ σ : v.L →+* ℂ, ‖σ v.z‖ ≤ 2
  dense {p : MvPolynomial Unit K} : p ≠ 0 → ∀ᶠ v in u, v.ev p ≠ 0
  tendsto_ma {κ : Type} [Finite κ] {P : MvPolynomial κ (MvPolynomial Unit K)}
    (h : Unimod P) :
    Tendsto (fun v : SingleAlgebraicSample K ↦ ma (MvPolynomial.map v.ev P)) u
      (𝓝 (ma ((sumAlgEquiv K κ Unit).symm P)))

def SingleSamplingExists : Prop :=
  ∀ {α : Type} [Finite α] (p : α → Nat.Primes), Function.Injective p →
    ∀ (x : (j : α) → ℚ_[p j]), (∀ j, ‖x j‖ = 1) →
    ∀ (r : α → ℝ), (∀ j, 0 < r j) →
    ∀ (K : Type) [Field K] [NumberField K],
      ∃ u : Filter (SingleAlgebraicSample K), SingleSampleFilter u ∧
        ∀ j (τ : K →+* ℚ_[p j]), ∀ᶠ v in u,
          ∃ σ : v.L →+* ℚ_[p j], σ.comp (algebraMap K v.L) = τ ∧ dist (σ v.z) (x j) < r j

end

/-! ## Primitivity -/

namespace Induct

variable {R S : Type} [CommRing R] [CommRing S]

lemma primitive_map (e : R ≃+* S) {P : MvPolynomial κ R} (h : Primitive P) :
    Primitive (MvPolynomial.map e.toRingHom P) := by
  intro c hc
  obtain ⟨c,rfl⟩ := e.surjective c
  apply IsUnit.map _ (h c (fun d ↦ ?_))
  have : e c ∣ e (P.coeff d) := by simpa only [coeff_map] using! hc d
  simpa using map_dvd e.symm this

lemma grouped {P : MvPolynomial κ (MvPolynomial Unit R)} (h : Primitive P) :
    Primitive ((sumAlgEquiv R κ Unit).symm P) := by
  intro c hc
  have : IsUnit (C c : MvPolynomial Unit R) := h _ fun d ↦
    (C_dvd_iff_dvd_coeff ..).mpr fun d' ↦ by
      change c ∣ coeff d' (coeff d P)
      rw [← coeff_sumAlgEquiv_symm]
      exact hc _
  simpa using this.map (eval 0)

attribute [local instance] algebraMvPolynomial in
lemma clears [IsDomain R] [UniqueFactorizationMonoid R]
    {P : MvPolynomial κ (MvPolynomial Unit R)} (h : Primitive P) :
    ∃ c : R, c ≠ 0 ∧ C c ∈ Ideal.span (Set.range (fun d ↦ P.coeff d)) := by
  by_contra! bad
  let T := MvPolynomial Unit (FractionRing R)
  let I := Ideal.span (Set.range (fun d ↦ P.coeff d))
  have hd : Ideal.map (algebraMap _ T) I ≠ ⊤ := by
    rw [IsLocalization.map_algebraMap_ne_top_iff_disjoint (R⁰.map C)]
    exact Set.disjoint_left.mpr (by rintro _ ⟨c,hc,rfl⟩; exact bad c (nonZeroDivisors.ne_zero hc))
  obtain ⟨J,hJ,hIJ⟩ := Ideal.exists_le_maximal _ hd
  let q := J.under (MvPolynomial Unit R)
  have hq : q.height = 1 := by
    let e := (uniqueAlgEquiv (FractionRing R) Unit).toRingEquiv
    have := Ideal.map_isMaximal_of_equiv (p := J) e
    rw [IsLocalization.height_under (R⁰.map C), ← e.height_map J]
    exact IsPrincipalIdealRing.height_eq_one_of_isMaximal _ (Polynomial.not_isField _)
  have := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hq
  refine Ideal.IsPrime.ne_top' (q.eq_top_of_isUnit_mem
    (Submodule.IsPrincipal.generator_mem q) (h _ (fun d ↦ ?_)))
  exact (Submodule.IsPrincipal.mem_iff_generator_dvd q).mp
    ((Ideal.map_le_iff_le_comap.mp hIJ) (Ideal.subset_span (Set.mem_range_self d)))

public lemma span_map (f : R →+* S) (P : MvPolynomial κ R) :
    Ideal.span (Set.range (fun d ↦ (P.map f).coeff d)) =
      Ideal.map f (Ideal.span (Set.range (fun d ↦ P.coeff d))) := by
  simp only [coeff_map, Ideal.map_span, ← Set.range_comp]
  rfl

variable {δ ι : Type}
local notation "ℛ" => MvPolynomial ι ℚ

lemma eventually_unimod [Finite ι] {u : Filter (Trial ι)} (hu : Cloud u)
    {P : MvPolynomial κ (MvPolynomial Unit ℛ)} (h : Primitive P) :
    ∀ᶠ t in u, Unimod (P.map (MvPolynomial.map t.ev)) := by
  obtain ⟨c,hc,mem⟩ := clears h
  filter_upwards [hu.dense hc] with t ht
  rw [Unimod, span_map]
  apply Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ mem)
  rw [map_C]
  exact (isUnit_iff_ne_zero.mpr ht).map _

/-! ## Splitting -/

variable (e : δ ≃ Unit ⊕ ι)

def separate : MvPolynomial δ ℚ ≃+* MvPolynomial Unit ℛ :=
  ((renameEquiv _ e).trans (sumAlgEquiv ..)).toRingEquiv

abbrev combine (t : Trial ι) (v : SingleAlgebraicSample t.K) : Trial δ where
  K := v.L
  x := Sum.elim (fun _ ↦ v.z) (algebraMap t.K v.L ∘ t.x) ∘ e

lemma combine_ev (t : Trial ι) (v : SingleAlgebraicSample t.K) :
    ((combine e t v).ev : MvPolynomial δ ℚ →+* v.L) =
      (v.ev.comp (MvPolynomial.map t.ev)).comp (separate e).toRingHom := by
  apply ringHom_ext' (RingHom.ext_rat ..)
  intro i
  change aeval (R := ℚ)
    (Sum.elim (fun _ ↦ v.z) (algebraMap t.K v.L ∘ t.x) ∘ e) (X i) =
    aeval (fun _ ↦ v.z)
      (MvPolynomial.map t.ev (sumAlgEquiv ℚ Unit ι <| rename e (X i)))
  cases h : e i <;> simp [h, Trial.ev]

def reindex : κ ⊕ δ ≃ (κ ⊕ Unit) ⊕ ι :=
  ((Equiv.refl κ).sumCongr e).trans (Equiv.sumAssoc ..).symm

lemma regroup (P : MvPolynomial (κ ⊕ δ) ℚ) :
    MvPolynomial.map (separate e).toRingHom (sumAlgEquiv _ κ δ P) =
      sumAlgEquiv _ κ Unit (sumAlgEquiv _ _ ι (rename (reindex e) P)) := by
  induction P using MvPolynomial.induction_on with
  | C => simp [separate]
  | add _ _ h g => simp only [map_add, h, g]
  | mul_X _ i h =>
    simp only [map_mul, h]
    congr 1
    cases i with
    | inl i => simp [reindex]
    | inr i => cases he : e i <;> simp [separate, reindex, he]

variable [Finite ι] [Finite δ] [MahlerHeightLaws]

lemma combine_cloud {u : Filter (Trial ι)} (hu : Cloud u)
    {l : (t : Trial ι) → Filter (SingleAlgebraicSample t.K)} (hl : ∀ t, SingleSampleFilter (l t)) :
    Cloud (u.bind fun t ↦ (l t).map (combine e t)) := by
  constructor
  · have := hu.neBot
    exact neBot_bind _ _ fun t ↦ (hl t).neBot.map _
  · simp only [eventually_bind, eventually_map]
    filter_upwards [hu.integral] with t ht
    filter_upwards [(hl t).integral] with v hv i
    change IsIntegral ℤ (Sum.elim _ _ (e i) : v.L)
    cases e i with
    | inl => exact hv
    | inr j => exact (ht j).map (algebraMap t.K v.L).toIntAlgHom
  · simp only [eventually_bind, eventually_map]
    filter_upwards [hu.small] with t ht
    filter_upwards [(hl t).small] with v hv σ i
    change v.L →+* ℂ at σ
    change ‖σ (Sum.elim _ _ (e i))‖ ≤ 2
    cases e i with
    | inl => exact hv σ
    | inr j => exact ht (σ.comp (algebraMap ..)) j
  · intro p hp
    obtain ⟨d,hd⟩ := MvPolynomial.ne_zero_iff.mp ((map_ne_zero_iff _
      (separate e).injective).mpr hp)
    simp only [eventually_bind, eventually_map, combine_ev]
    filter_upwards [hu.dense hd] with t ht
    exact (hl t).dense (MvPolynomial.ne_zero_iff.mpr ⟨d, by rwa [coeff_map]⟩)
  · intro κ _ P hP
    let Q := P.map (separate e).toRingHom
    have hQ : Primitive Q := primitive_map _ hP
    let G := (sumAlgEquiv ℛ κ Unit).symm Q
    refine tendsto_nhds.mpr fun s hs h ↦ ?_
    have h₀ : ma ((sumAlgEquiv ℚ _ ι).symm G) ∈ s := by
      have r := regroup e ((sumAlgEquiv ℚ κ δ).symm P)
      rw [AlgEquiv.apply_symm_apply] at r
      unfold G Q
      rw [r, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
        MahlerHeightLaws.ma_rename (reindex e).injective]
      exact h
    have h₁ : ∀ᶠ t in u, ma (G.map t.ev) ∈ s :=
      (hu.tendsto_ma (grouped hQ)).eventually (hs.mem_nhds h₀)
    rw [← eventually_mem_set]
    simp only [eventually_bind, eventually_map, Set.mem_preimage]
    filter_upwards [h₁, eventually_unimod hu hQ] with t ht ht'
    have h₂ : ma ((sumAlgEquiv t.K κ Unit).symm (Q.map (MvPolynomial.map t.ev))) ∈ s := by
      rw [← (sumAlgEquiv ℛ κ Unit).apply_symm_apply Q, ← sumAlgEquiv_map,
        AlgEquiv.symm_apply_apply]
      exact ht
    filter_upwards [((hl t).tendsto_ma ht').eventually (hs.mem_nhds h₂)] with v hv
    rw [combine_ev, ← MvPolynomial.map_map, ← MvPolynomial.map_map]
    exact hv

include e in
lemma step (one : SingleSamplingExists) (h : LocalSamples ι) : LocalSamples δ := by
  intro α _ p hp x hx r hr
  obtain ⟨u,hu,hx'⟩ := h p hp (fun j i ↦ x j (e.symm (.inr i))) (fun _ _ ↦ hx _ _) r hr
  choose l hl hz using fun t : Trial ι ↦ one p hp (fun j ↦ x j (e.symm (.inl ())))
    (fun _ ↦ hx _ _) r hr t.K
  refine ⟨_, combine_cloud e hu hl, fun j ↦ ?_⟩
  simp only [eventually_bind, eventually_map]
  filter_upwards [hx' j] with t ht
  obtain ⟨τ,hτ⟩ := ht
  filter_upwards [hz t j τ] with v hv
  obtain ⟨σ,rfl,hσ⟩ := hv
  refine ⟨σ, fun i ↦ ?_⟩
  obtain ⟨i,rfl⟩ := e.symm.surjective i
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  cases i with
  | inl => exact hσ
  | inr i => exact hτ i

lemma base [IsEmpty ι] : LocalSamples ι := by
  let t : Trial ι := { K := ℚ, x := 0 }
  have he (p) : (C (t.ev p : ℚ) : ℛ) = p := by
    obtain ⟨x,rfl⟩ := C_surjective ι p
    simp [t, Trial.ev]
  intro α _ p _ _ _ _ _
  refine ⟨pure t, ⟨inferInstance, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · intro q hq
    rw [eventually_pure]
    exact fun h ↦ hq (by rw [← he q, h]; exact map_zero _)
  · intro κ _ P _
    have hid : (P.map (t.ev : ℛ →+* ℚ)).map C = P := by
      ext d : 1
      rw [coeff_map, coeff_map, he]
    have hr : rename (Sum.inl : κ → κ ⊕ ι) (P.map t.ev) = (sumAlgEquiv ℚ κ ι).symm P := by
      apply (sumAlgEquiv ℚ κ ι).injective
      rw [sumAlgEquiv_rename_inl, hid, AlgEquiv.apply_symm_apply]
    rw [← hr, MahlerHeightLaws.ma_rename Sum.inl_injective, tendsto_pure_left]
    exact fun _ ↦ mem_of_mem_nhds
  · intro j
    exact eventually_pure.mpr ⟨algebraMap ℚ _, fun i ↦ isEmptyElim i⟩

end Induct

public theorem LocalSamplingExists.of_prerequisites [MahlerHeightLaws] (one : SingleSamplingExists) : LocalSamplingExists := by
  intro ι hi
  generalize hn : Nat.card ι = n
  induction n generalizing ι with
  | zero =>
    have := (Finite.equivFinOfCardEq hn).isEmpty
    exact @Induct.base ι _ _ _
  | succ n ih =>
    obtain ⟨e⟩ : Nonempty (ι ≃ Unit ⊕ Fin n) :=
      Finite.card_eq.mp (by rw [hn, Nat.card_sum, Nat.card_fin, Nat.card_unique, add_comm])
    exact Induct.step e one (ih _ (Nat.card_fin _))

end OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling
