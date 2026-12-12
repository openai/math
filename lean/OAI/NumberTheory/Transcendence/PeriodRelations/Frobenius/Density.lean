module

public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
import OAI.NumberTheory.Transcendence.Arith.Place.QBot

/-!
# Natural density on places

`HasDensity`, `full`: relative asymptotic density on a set with
a height, and filter of density-one sets. Here we specialize to
finite places of a number field (`PlaceDensity`, `fullPlaces`)
and rational primes (`PrimeDensity`, `fullPrimes`), with height
just the norm, resp. the rational prime.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius

open Filter Topology Arith

structure Scale (α : Type*) where
  height : α → ℕ
  finite (n : ℕ) : {x | height x ≤ n}.Finite
  infinite : Infinite α

variable {α : Type*} (w : Scale α)

/-- Relative frequency. -/
def Scale.ratio (S : Set α) (n : ℕ) : ℝ :=
  {x | w.height x ≤ n ∧ x ∈ S}.ncard / ({x | w.height x ≤ n}.ncard : ℝ)

/-- Relative asymptotic density. -/
def HasDensity (S : Set α) (d : ℝ) : Prop :=
  Tendsto (w.ratio S) atTop (𝓝 d)

namespace Scale

lemma total_atTop : Tendsto (fun n => ({x | w.height x ≤ n}.ncard : ℝ)) atTop atTop := by
  have := w.infinite
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun k => ?_)
  obtain ⟨s, -, hs, rfl⟩ := (Set.infinite_univ (α := α)).exists_subset_ncard_eq k
  obtain ⟨N, hN⟩ := (hs.image w.height).bddAbove
  filter_upwards [eventually_ge_atTop N] with n hn
  exact Set.ncard_le_ncard (fun x hx => (hN (Set.mem_image_of_mem _ hx)).trans hn) (w.finite n)

lemma ratio_nonneg (S : Set α) (n) : 0 ≤ w.ratio S n := by
  unfold ratio
  positivity

lemma ratio_mono {S T : Set α} (h : S ⊆ T) (n) :
    w.ratio S n ≤ w.ratio T n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
    (Set.inter_subset_inter_right _ h) ((w.finite n).inter_of_left _))) (by positivity)

lemma ratio_union_le (S T : Set α) (n) :
    w.ratio (S ∪ T) n ≤ w.ratio S n + w.ratio T n := by
  unfold ratio
  rw [← add_div, ← Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  exact (congrArg Set.ncard (Set.inter_union_distrib_left _ S T)).le.trans
    (Set.ncard_union_le ..)

lemma ratio_union {S T : Set α} (h : Disjoint S T) (n) :
    w.ratio (S ∪ T) n = w.ratio S n + w.ratio T n := by
  unfold ratio
  rw [← add_div, ← Nat.cast_add]
  refine congrArg (fun k : ℕ => (k : ℝ) / _) ?_
  exact (congrArg Set.ncard (Set.inter_union_distrib_left _ S T)).trans
    (Set.ncard_union_eq (h.mono Set.inter_subset_right Set.inter_subset_right)
      ((w.finite n).inter_of_left _) ((w.finite n).inter_of_left _))

lemma hasDensity_finite {S : Set α} (hs : S.Finite) : HasDensity w S 0 := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop w.total_atTop (a := S.ncard)) (w.ratio_nonneg S) ?_
  intro n
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
    Set.inter_subset_right hs)) (by positivity)

lemma hasDensity_univ : HasDensity w Set.univ 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [w.total_atTop.eventually (eventually_gt_atTop 0)] with n hn
  simp [ratio, div_self hn.ne']

end Scale

namespace HasDensity

variable {w} {S T : Set α} {a b : ℝ}

lemma unique (hs : HasDensity w S a) (ht : HasDensity w S b) : a = b :=
  tendsto_nhds_unique hs ht

lemma le (hs : HasDensity w S a) (ht : HasDensity w T b) (h : S ⊆ T) :
    a ≤ b :=
  le_of_tendsto_of_tendsto' hs ht (w.ratio_mono h)

lemma infinite (hs : HasDensity w S a) (ha : a ≠ 0) : S.Infinite :=
  fun h => ha (hs.unique (w.hasDensity_finite h))

lemma squeeze {U : Set α} (hs : HasDensity w S a) (ht : HasDensity w T a)
    (hl : S ⊆ U) (hr : U ⊆ T) : HasDensity w U a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hs ht (w.ratio_mono hl) (w.ratio_mono hr)

lemma superset_one (hs : HasDensity w S 1) (h : S ⊆ T) : HasDensity w T 1 :=
  hs.squeeze w.hasDensity_univ h (Set.subset_univ _)

lemma subset_zero (hs : HasDensity w S 0) (h : T ⊆ S) : HasDensity w T 0 :=
  (w.hasDensity_finite Set.finite_empty).squeeze hs (Set.empty_subset _) h

lemma union (hs : HasDensity w S a) (ht : HasDensity w T b)
    (h : Disjoint S T) : HasDensity w (S ∪ T) (a + b) :=
  (Tendsto.add hs ht).congr (fun n => (w.ratio_union h n).symm)

lemma sdiff (hs : HasDensity w S a) (ht : HasDensity w T b)
    (h : T ⊆ S) : HasDensity w (S \ T) (a - b) := by
  refine (Tendsto.sub hs ht).congr ?_
  intro n
  rw [sub_eq_iff_eq_add, ← w.ratio_union Set.disjoint_sdiff_left, Set.sdiff_union_of_subset h]

lemma compl (hs : HasDensity w S a) : HasDensity w Sᶜ (1 - a) := by
  simpa [Set.sdiff_eq] using w.hasDensity_univ.sdiff hs (Set.subset_univ _)

lemma union_zero (hs : HasDensity w S a) (ht : HasDensity w T 0) :
    HasDensity w (S ∪ T) a := by
  simpa only [Set.union_sdiff_self, add_zero] using
    hs.union (ht.subset_zero (Set.sdiff_subset (t := S))) Set.disjoint_sdiff_right

lemma sdiff_zero (hs : HasDensity w S a) (ht : HasDensity w T 0) :
    HasDensity w (S \ T) a := by
  simpa [Set.sdiff_eq] using (hs.compl.union_zero ht).compl

lemma inter_one (hs : HasDensity w S a) (ht : HasDensity w T 1) :
    HasDensity w (S ∩ T) a := by
  simpa [Set.sdiff_eq] using hs.sdiff_zero (by simpa using ht.compl : HasDensity w Tᶜ 0)

end HasDensity

namespace Scale

/-- Filter of sets of asymptotic density one. -/
def full : Filter α where
  sets := {S | HasDensity w S 1}
  univ_sets := w.hasDensity_univ
  sets_of_superset := fun h => HasDensity.superset_one h
  inter_sets := HasDensity.inter_one

lemma mem_full {S : Set α} : S ∈ w.full ↔ HasDensity w S 1 := Iff.rfl

lemma frequently_full {P : α → Prop} :
    (∃ᶠ x in w.full, P x) ↔ ¬ HasDensity w {x | P x} 0 := by
  apply not_congr
  change HasDensity w {x | P x}ᶜ 1 ↔ _
  constructor <;> intro h <;> simpa using h.compl

lemma full_le_cofinite : w.full ≤ cofinite := by
  intro S h
  rw [mem_full]
  change Sᶜ.Finite at h
  simpa using (w.hasDensity_finite h).compl

instance : w.full.NeBot :=
  neBot_iff.mpr (mt empty_mem_iff_bot.mpr (fun h =>
    one_ne_zero (((w.mem_full).mp h).unique (w.hasDensity_finite Set.finite_empty))))

end Scale

variable {w}

lemma HasDensity.frequently {S : Set α} {a : ℝ} (hs : HasDensity w S a) (ha : a ≠ 0) :
    ∃ᶠ x in w.full, x ∈ S :=
  w.frequently_full.mpr fun h => ha (hs.unique h)

lemma HasDensity.congr {S T : Set α} {a : ℝ} (hs : HasDensity w S a)
    (h : ∀ᶠ x in w.full, x ∈ S ↔ x ∈ T) : HasDensity w T a := by
  rw [Filter.eventually_iff, w.mem_full] at h
  have hn : HasDensity w {x | x ∈ S ↔ x ∈ T}ᶜ 0 := by simpa using h.compl
  refine (hs.inter_one h).squeeze (hs.union_zero hn) (fun x hx => hx.2.mp hx.1) ?_
  intro x hx
  exact or_iff_not_imp_left.mpr fun hr e => hr (e.mpr hx)

lemma density_preimage_bijective {β : Type*} {v : Scale β} (f : α → β)
    (hf : Function.Bijective f) (he : w.height = v.height ∘ f) (S : Set β) (a) :
    HasDensity w (f ⁻¹' S) a ↔ HasDensity v S a := by
  have E (T : Set β) : (f ⁻¹' T).ncard = T.ncard := by
    rw [← Set.ncard_image_of_injective _ hf.injective,
      Set.image_preimage_eq _ hf.surjective]
  have : w.ratio (f ⁻¹' S) = v.ratio S := by
    funext n
    simp only [Scale.ratio, he]
    conv => rhs; arg 1; rw [← E]
    conv => rhs; arg 2; rw [← E]
    rfl
  rw [HasDensity, this, HasDensity]

/-! ## Places -/

variable (K : Type*) [Field K] [NumberField K]

lemma infinite_places : Infinite (FinPlace K) :=
  Infinite.of_surjective _ FinPlace.resPrime_surjective

def placeScale : Scale (FinPlace K) where
  height v := Ideal.absNorm v.asIdeal
  finite n := (Ideal.finite_setOfPred_absNorm_le n).preimage
    (f := IsDedekindDomain.HeightOneSpectrum.asIdeal)
    (fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext)
  infinite := infinite_places K

def primeScale : Scale Nat.Primes where
  height p := p.val
  finite n := (Set.finite_Iic n).preimage (f := fun p : Nat.Primes => p.val)
    (fun _ _ _ _ => Subtype.ext)
  infinite := inferInstance

variable {K}

/-- Natural density on finite places, by norm. -/
abbrev PlaceDensity (S : Set (FinPlace K)) (d : ℝ) : Prop :=
  HasDensity (placeScale K) S d

/-- Natural density on primes. -/
abbrev PrimeDensity (S : Set Nat.Primes) (d : ℝ) : Prop :=
  HasDensity primeScale S d

variable (K) in
/-- Filter of places of density one. -/
abbrev fullPlaces : Filter (FinPlace K) := (placeScale K).full

/-- Filter of primes of density one. -/
abbrev fullPrimes : Filter Nat.Primes := primeScale.full

lemma placeDensity_iff {S : Set (FinPlace K)} {d : ℝ} :
    PlaceDensity S d ↔
      Tendsto (fun n =>
        {v : FinPlace K | Ideal.absNorm v.asIdeal ≤ n ∧ v ∈ S}.ncard /
        ({v : FinPlace K | Ideal.absNorm v.asIdeal ≤ n}.ncard : ℝ))
        atTop (𝓝 d) :=
  Iff.rfl

lemma primeDensity_iff {S : Set Nat.Primes} {d : ℝ} :
    PrimeDensity S d ↔
      Tendsto (fun n =>
        {p : Nat.Primes | p.val ≤ n ∧ p ∈ S}.ncard /
        ({p : Nat.Primes | p.val ≤ n}.ncard : ℝ)) atTop (𝓝 d) :=
  Iff.rfl

lemma placeDensity_rank_one (h : Module.finrank ℚ K = 1)
    {S : Set Nat.Primes} {d : ℝ} :
    PlaceDensity {v : FinPlace K | v.resPrime ∈ S} d ↔ PrimeDensity S d :=
  density_preimage_bijective FinPlace.resPrime
    ⟨FinPlace.resPrime_injective h, FinPlace.resPrime_surjective⟩
    (funext fun v => v.absNorm_of_rank_one h) S d

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
