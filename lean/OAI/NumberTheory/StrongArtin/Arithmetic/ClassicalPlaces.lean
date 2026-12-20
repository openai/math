module

public import OAI.NumberTheory.StrongArtin.Arithmetic.Basis
public import OAI.NumberTheory.StrongArtin.Arithmetic.ProductFormula
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

/-! Comparison with places in Mathlib.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Function
open scoped Classical

namespace OAI.NumberTheory.StrongArtin

open NumberField IsDedekindDomain Filter Topology

variable {K : NF}

lemma Places.eq_of_imp {v w : Places K}
    (h : ∀ x : K, ‖v.emb x‖ < 1 → ‖w.emb x‖ < 1) : v = w := by
  by_contra hne
  obtain ⟨z,hz⟩ := NormedField.exists_lt_norm w.loc 1
  let U : Set (∀ u : Places K, u.loc) :=
    {x | ‖x v‖ < 1 ∧ 1 < ‖x w‖}
  have hu : IsOpen U := (isOpen_lt (continuous_apply v).norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_apply w).norm)
  have hn : U.Nonempty := ⟨Pi.single w z, by simpa [U,hne]⟩
  obtain ⟨x,hx⟩ := K.weak_approximation.exists_mem_open hu hn
  exact (h x hx.1).not_gt hx.2

section
variable {D E F : Type*} [Field D] [NormedField E]
    [NormedField F]

lemma exists_extend_field [CompleteSpace F] (f : D →+* E) (g : D →+* F)
    (hf : DenseRange f) (h : ∀ x, ‖f x‖ < 1 → ‖g x‖ < 1) :
    ∃ e : E →+* F, Continuous e ∧ ∀ x, e (f x) = g x := by
  let : UniformSpace D := UniformSpace.comap f inferInstance
  have hu : IsUniformInducing f := ⟨rfl⟩
  have hg : UniformContinuous g := by
    rw [UniformContinuous, ← hu.comap_uniformity,
      (Metric.uniformity_basis_dist.comap _).tendsto_iff Metric.uniformity_basis_dist]
    intro ε hε
    by_cases ht : ∃ x : D, x ≠ 0 ∧ ‖f x‖ < 1
    · obtain ⟨x,hx,hfx⟩ := ht
      obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (h x hfx)
      let y := x ^ n
      have hy : y ≠ 0 := pow_ne_zero _ hx
      have hfy : 0 < ‖f y‖ := by simpa using hy
      have hgy : 0 < ‖g y‖ := by simpa using hy
      refine ⟨‖f y‖, hfy, ?_⟩
      rintro ⟨a,b⟩ (hab : dist (f _) (f _) < _)
      change dist (g _) (g _) < ε
      have hx := h ((a-b)/y)
      simp only [map_div₀,map_sub,norm_div,← dist_eq_norm,
        div_lt_one hfy,div_lt_one hgy] at hx
      exact (hx hab).trans (by simpa [y])
    · refine ⟨1,one_pos,?_⟩
      rintro ⟨a,b⟩ (hab : dist (f _) (f _) < _)
      change dist (g _) (g _) < ε
      have : a=b := by
        by_contra hx
        exact ht ⟨a-b,sub_ne_zero.mpr hx,by rwa [map_sub,← dist_eq_norm]⟩
      rwa [this,dist_self]
  exact ⟨IsDenseInducing.extendRingHom hu hf hg,
    (uniformContinuous_uniformly_extend hu hf hg).continuous,
    (hu.isDenseInducing hf).extend_eq hg.continuous⟩

lemma equiv_extend_field [CompleteSpace E] [CompleteSpace F] (f : D →+* E) (g : D →+* F)
    (hf : DenseRange f) (hg : DenseRange g) (h : ∀ x, ‖f x‖ < 1 ↔ ‖g x‖ < 1) :
    ∃ e : E ≃+* F, Continuous e ∧ Continuous e.symm ∧ ∀ x, e (f x) = g x := by
  obtain ⟨e,ce,he⟩ := exists_extend_field f g hf (fun x => (h x).mp)
  obtain ⟨d,cd,hd⟩ := exists_extend_field g f hg (fun x => (h x).mpr)
  refine ⟨RingEquiv.ofRingHom e d ?_ ?_,ce,cd,he⟩
  · exact DFunLike.coe_injective (hg.equalizer (ce.comp cd) continuous_id
      (funext fun x => by simp [hd,he]))
  · exact DFunLike.coe_injective (hf.equalizer (cd.comp ce) continuous_id
      (funext fun x => by simp [he,hd]))

end

namespace FinitePlaces
variable (v : FinitePlaces K)

/-- The prime ideal associated to the place. -/
def ideal : Ideal (𝓞 K) where
  carrier := {x | ‖v.emb x‖ < 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ‖v.emb _‖ < 1
    change ‖v.emb (↑x+↑y)‖ < 1
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hx hy)
  smul_mem' a x hx := by
    change ‖v.emb (↑a*↑x)‖ < 1
    rw [map_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (v.2.integral a.prop)).trans_lt hx

lemma mem_ideal (x : 𝓞 K) : x ∈ v.ideal ↔ ‖v.emb x‖ < 1 := Iff.rfl

lemma prime_mem_ideal : (v.1.val : 𝓞 K) ∈ v.ideal := by
  simp only [mem_ideal]
  change ‖v.emb (algebraMap (𝓞 K) K _)‖ < 1
  rw [map_natCast,map_natCast,
    ← map_natCast (algebraMap (Spot.fin v.1).base v.loc),norm_algebraMap']
  exact Padic.norm_p_lt_one

def prime : HeightOneSpectrum (𝓞 K) where
  asIdeal := v.ideal
  isPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).mpr (by simp [mem_ideal]), ?_⟩
    intro x y
    rw [mem_ideal,mem_ideal,mem_ideal]
    change ‖v.emb (↑x*↑y)‖ < 1 → _
    rw [map_mul,norm_mul]
    contrapose!
    exact fun h => one_le_mul_of_one_le_of_one_le h.1 h.2
  ne_bot := by
    intro h
    have hp := v.prime_mem_ideal
    rw [h,Ideal.mem_bot] at hp
    exact (Nat.cast_ne_zero.mpr v.1.prop.ne_zero) hp

lemma embedding_lt_one (x : K) :
    ‖FinitePlace.embedding v.prime x‖ < 1 ↔ ‖v.emb x‖ < 1 := by
  obtain ⟨n,⟨d,hd⟩,h⟩ := v.prime.exists_primeCompl_mul_eq_or_mul_eq x
  have h₁ := (FinitePlace.norm_eq_one_iff_notMem K v.prime d).mpr hd
  have h₂ : ‖v.emb (algebraMap (𝓞 K) K d)‖ = 1 :=
    le_antisymm (v.2.integral d.prop) (not_lt.mp hd)
  rcases h with h|h
  · have h₃ := FinitePlace.norm_lt_one_iff_mem K v.prime n
    change _ ↔ ‖v.emb (algebraMap (𝓞 K) K n)‖ < 1 at h₃
    rwa [← h,map_mul,map_mul,norm_mul,norm_mul,h₁,h₂,mul_one,mul_one] at h₃
  · rw [← h,map_mul,norm_mul] at h₁ h₂
    exact iff_of_false
      (not_lt.mpr (h₁ ▸ mul_le_of_le_one_right (norm_nonneg _) (FinitePlace.norm_le_one ..)))
      (not_lt.mpr (h₂ ▸ mul_le_of_le_one_right (norm_nonneg _) (v.2.integral n.prop)))

lemma injective_prime : Injective (prime (K := K)) := by
  rintro v w h
  have e : v.place = w.place := Places.eq_of_imp fun x => by
    change ‖v.emb _‖ < 1 → ‖w.emb _‖ < 1
    rw [← embedding_lt_one, ← embedding_lt_one,h]
    exact id
  rcases v with ⟨p,v⟩
  rcases w with ⟨q,w⟩
  cases e
  rfl

lemma surjective_prime : Surjective (prime (K := K)) := by
  intro P
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (HeightOneSpectrum.one_lt_absNorm P).ne'
  let a : Nat.Primes := ⟨p,hp⟩
  let b : Place K (.fin a) → FinitePlaces K := fun v => ⟨a,v⟩
  suffices ∃ v ∈ Finset.univ, P.asIdeal ≤ (b v).prime.asIdeal by
    obtain ⟨v,-,hv⟩ := this
    exact ⟨b v,HeightOneSpectrum.ext (P.isMaximal.eq_of_le (b v).prime.isPrime.ne_top hv).symm⟩
  apply (Ideal.subset_union_prime (I := P.asIdeal)
    (f := fun v => (b v).prime.asIdeal) (s := Finset.univ)
    (Classical.ofNonempty) (Classical.ofNonempty) (fun v _ _ _ => (b v).prime.isPrime)).mp
  intro x hx
  have hpx : (a.val : ℤ) ∣ Algebra.norm ℤ x :=
    (Int.natCast_dvd_natCast.mpr hpd).trans (Ideal.absNorm_dvd_norm_of_mem hx)
  have h : ‖algebraMap ℚ (Spot.fin a).base (Algebra.norm ℚ (x : K))‖ < 1 := by
    rw [← Algebra.coe_norm_int,map_intCast]
    have : Fact a.val.Prime := ⟨hp⟩
    exact Padic.norm_intCast_lt_one_iff.mpr hpx
  rw [Place.absNorm,norm_prod] at h
  simp_rw [Local.norm_absNorm,Local.abs_eq] at h
  simp only [Set.mem_iUnion,Finset.mem_univ,exists_prop,true_and,
    SetLike.mem_coe]
  change ∃ v, ‖(b v).emb x‖ < 1
  by_contra! hall
  exact h.not_ge (Finset.one_le_prod₀ (fun v _ => one_le_pow₀ (hall v)))

def primeEquiv (K : NF) : FinitePlaces K ≃ HeightOneSpectrum (𝓞 K) :=
  Equiv.ofBijective prime ⟨injective_prime,surjective_prime⟩

lemma exists_adic :
    ∃ e : v.loc ≃+* v.prime.adicCompletion K,
      Continuous e ∧ Continuous e.symm ∧ ∀ x, e (v.emb x) = algebraMap K _ x :=
  equiv_extend_field v.emb.toRingHom (FinitePlace.embedding v.prime)
    v.2.dense (v.prime.denseRange_algebraMap K) (fun x => (v.embedding_lt_one x).symm)

/-- The canonical identification of the completion. -/
def adic : v.loc ≃+* v.prime.adicCompletion K := (exists_adic v).choose

@[fun_prop] lemma continuous_adic : Continuous v.adic := (exists_adic v).choose_spec.1

@[fun_prop] lemma continuous_adic_symm : Continuous v.adic.symm :=
  (exists_adic v).choose_spec.2.1

lemma adic_emb (x) : v.adic (v.emb x) = algebraMap K _ x :=
  (exists_adic v).choose_spec.2.2 x

lemma adic_lt_one (x) : ‖v.adic x‖ < 1 ↔ ‖x‖ < 1 := by
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one,
    ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  constructor
  · intro h
    simpa [Function.comp_def] using
      (v.continuous_adic_symm.tendsto 0).comp h
  · intro h
    simpa [Function.comp_def] using (v.continuous_adic.tendsto 0).comp h

lemma adic_integral (x) : v.adic x ∈ v.prime.adicCompletionIntegers K ↔ ‖x‖ ≤ 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers,
    ← Valued.toNormedField.norm_le_one_iff]
  by_cases hx : x = 0
  · simp [hx]
  rw [← not_lt,← not_lt,← inv_lt_one₀ (by simpa using hx),
    ← inv_lt_one₀ (show 0 < ‖x‖ from by simpa), ← norm_inv,
    ← map_inv₀,adic_lt_one,norm_inv]

end FinitePlaces

namespace Place
variable (v : Place K .inf)

def infinite : InfinitePlace K := .mk v.barEmb.toRingHom

lemma infinite_apply (x) : v.infinite x = ‖v.emb x‖ :=
  Local.norm_map v.loc.barEmb (v.emb x)

lemma injective_infinite : Injective (infinite (K := K)) := by
  intro v w h
  have : (⟨_,v⟩ : Places K) = ⟨_,w⟩ := Places.eq_of_imp fun x => by
    change ‖v.emb _‖ < 1 → ‖w.emb _‖ < 1
    rw [← infinite_apply, ← infinite_apply,h]
    exact id
  cases this
  rfl

lemma surjective_infinite : Surjective (infinite (K := K)) := by
  intro w
  let a : K →ₐ[ℚ] Spot.inf.bar := w.embedding.toRatAlgHom
  let v := ofEmb a
  refine ⟨v,?_⟩
  obtain ⟨i,e⟩ := v.exists_point a rfl
  ext x
  rw [infinite_apply, ← Local.norm_map i, ← w.norm_embedding_eq]
  rw [show i (v.emb x) = a x from DFunLike.congr_fun e x]
  rfl

def infiniteEquiv (K : NF) : Place K .inf ≃ InfinitePlace K :=
  Equiv.ofBijective infinite ⟨injective_infinite,surjective_infinite⟩

end Place

lemma infinite_dense {A : Type*} [Field A] (w : InfinitePlace A) :
    DenseRange (algebraMap A w.Completion) := by
  refine Dense.mono ?_ (InfinitePlace.Completion.denseRange_coe w)
  exact fun _ ⟨x,e⟩ => ⟨x.ofAbs,e⟩

lemma infinite_norm {A : Type*} [Field A] (w : InfinitePlace A) (x) :
    ‖algebraMap A w.Completion x‖ = w x :=
  InfinitePlace.Completion.norm_coe w ((WithAbs.equiv _).symm x)

namespace Place
variable (v : Place K .inf)

lemma exists_completion :
    ∃ e : v.loc ≃+* v.infinite.Completion,
      Continuous e ∧ Continuous e.symm ∧ ∀ x, e (v.emb x) = algebraMap K _ x :=
  equiv_extend_field v.emb.toRingHom _ v.dense (infinite_dense _) (fun x => by
    rw [infinite_norm,infinite_apply]; rfl)

def completion : v.loc ≃+* v.infinite.Completion := (exists_completion v).choose

@[fun_prop] lemma continuous_completion : Continuous v.completion :=
  (exists_completion v).choose_spec.1

@[fun_prop] lemma continuous_completion_symm : Continuous v.completion.symm :=
  (exists_completion v).choose_spec.2.1

lemma completion_emb (x) : v.completion (v.emb x) = algebraMap K _ x :=
  (exists_completion v).choose_spec.2.2 x

lemma norm_completion (x) : ‖v.completion x‖ = ‖x‖ :=
  v.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun y => by
    rw [completion_emb,infinite_norm,infinite_apply]

open scoped ComplexConjugate in
lemma isReal_infinite : v.infinite.IsReal ↔ v.loc = .real := by
  erw [infinite,InfinitePlace.isReal_mk_iff,ComplexEmbedding.isReal_iff]
  have c : Continuous (show v.loc → ℂ from v.loc.barEmb) :=
    v.loc.isClosedEmbedding_barEmb.continuous
  have e : (∀ x : v.loc,
      conj (show ℂ from v.loc.barEmb x) = v.loc.barEmb x) ↔ v.loc = .real := by
    cases v.loc
    · exact iff_of_true (fun x => Complex.conj_ofReal x) rfl
    · refine iff_of_false (fun h => ?_) (by simp)
      have hh : conj Complex.I = Complex.I := h Complex.I
      have := congrArg Complex.im hh
      norm_num at this
  rw [← e]
  exact ⟨fun h x => v.dense.induction_on x (isClosed_eq (Complex.continuous_conj.comp c) c)
    (DFunLike.congr_fun h), fun h => DFunLike.ext _ _ fun x => h (v.emb x)⟩

lemma mult_infinite : v.infinite.mult = v.loc.degree := by
  simp only [InfinitePlace.mult,isReal_infinite]
  cases v.loc <;> simp

end Place

variable {L : NF}

lemma Place.infinite_comap (i : K.Emb L) (w : Place L .inf) :
    (w.comap i).infinite = w.infinite.comap i.toRingHom := by
  ext x
  rw [infinite_apply, InfinitePlace.comap_apply, infinite_apply,
    ← Local.norm_map (i.loc (w.comap i) w rfl), i.loc_emb]
  rfl

lemma FinitePlaces.prime_comap' (i : K.Emb L) (w : FinitePlaces L) (x : 𝓞 K)
    (y : 𝓞 L) (h : i x = y) :
    x ∈ (w.comap i).prime.asIdeal ↔ y ∈ w.prime.asIdeal := by
  change ‖(w.2.comap i).emb _‖ < 1 ↔ ‖w.emb y‖ < 1
  rw [← Local.norm_map (i.loc (w.2.comap i) w.2 rfl), i.loc_emb,h]

lemma FinitePlaces.prime_comap [Algebra K L] (w : FinitePlaces L) :
    (w.comap (algebraMap K L).toRatAlgHom).prime = w.prime.under (𝓞 K) := by
  ext x
  change _ ↔ algebraMap (𝓞 K) (𝓞 L) x ∈ w.prime.asIdeal
  exact prime_comap' _ w x _ rfl

end OAI.NumberTheory.StrongArtin
