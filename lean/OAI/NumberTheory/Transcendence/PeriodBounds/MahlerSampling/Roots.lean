module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Iteration
import OAI.NumberTheory.Transcendence.Shared.PadicSpread
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.FieldTheory.KummerPolynomial


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling

open Filter Function
open scoped Topology Arith.Local

variable {K : Type} [Field K]

@[expose] public section

/-- Roots of `Z^n - c`. -/
abbrev Ringlet (F : Type) [Field F] (c : ℕ) (n : Nat.Primes) :=
  {z : F // z ^ (n : ℕ) = (c : F)}

/-- `K[z]` obtained by adjoining an n-th root of c; every embedding of K
extends uniquely given any root in the target. -/
structure Radical (v : SingleAlgebraicSample K) (c : ℕ) (n : Nat.Primes) : Prop where
  pow_eq : v.z ^ (n : ℕ) = (c : v.L)
  bijective (F : Type) [Field F] :
    Bijective fun σ : v.L →+* F ↦ (σ.comp (algebraMap K v.L),
      (⟨σ v.z, by rw [← map_pow, pow_eq, map_natCast]⟩ : Ringlet F c n))

/-- The remaining convergence step. -/
def RadicalLimit : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {c : ℕ}, 1 < c →
    ∀ (n : ℕ → Nat.Primes), Tendsto (fun i ↦ (n i : ℕ)) atTop atTop →
    ∀ (v : ℕ → SingleAlgebraicSample K), (∀ i, Radical (v i) c (n i)) →
    ∀ {κ : Type} [Finite κ] {P : MvPolynomial κ (MvPolynomial Unit K)},
    Unimod P →
      Tendsto (fun i ↦ ma (P.map (v i).ev)) atTop
        (𝓝 (ma ((MvPolynomial.sumAlgEquiv K κ Unit).symm P)))

end

namespace Rad

/-! ## Local constraints -/

open Polynomial

lemma neighbor {p n : Nat.Primes} (hn : p ≠ n) {x : ℤ_[p]} (hx : ‖x‖ = 1) (a : ℤ_[p]) (c : ℕ)
    (h : dist (x ^ (n : ℕ)) c < ‖a‖) :
    ∃ z : Ringlet ℚ_[p] c n, dist z.val x < ‖a‖ := by
  have ha := (dist_nonneg.trans_lt h)
  have hnorm : ‖((n : ℕ) : ℤ_[p])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes p.2 n.2).mpr
      (fun e ↦ hn (Subtype.ext e)))
  let f := C a * (X ^ (n : ℕ) - (c : Polynomial ℤ_[p]))
  have hd : ‖aeval x (derivative f)‖ = ‖a‖ := by
    simp [f, derivative_X_pow, norm_mul, hnorm, hx]
  obtain ⟨y,hy,hxy,-⟩ := hensels_lemma (F := f) (a := x) (by
    rw [hd, sq]
    rw [dist_eq_norm] at h
    simpa [f, norm_mul] using mul_lt_mul_of_pos_left h ha)
  have he : y ^ (n : ℕ) = (c : ℤ_[p]) := by
    simpa [f, norm_pos_iff.mp ha, sub_eq_zero] using hy
  rw [hd] at hxy
  exact ⟨⟨y, by rw [← PadicInt.coe_pow, he, PadicInt.coe_natCast]⟩, hxy⟩

lemma frequent {α : Type} [Finite α] (p : α → Nat.Primes) (hp : Injective p)
    (x : (j : α) → ℤ_[p j]) (hx : ∀ j, ‖x j‖ = 1)
    (r : α → ℝ) (hr : ∀ j, 0 < r j) :
    ∃ c : ℕ, 1 < c ∧ ∃ᶠ n in cofinite, ∀ j,
      ∃ z : Ringlet ℚ_[p j] c n, dist z.val (x j) < r j := by
  obtain ⟨X,hX⟩ : ∃ X : ZHat, ∀ j, X (p j) = x j := by
    choose f hf using fun j ↦ ZHat.surjective_proj (p j) (x j)
    exact ⟨fun q ↦ Function.extend p f 0 q q, fun j ↦ by beta_reduce; rw [hp.extend_apply]; exact hf j⟩
  choose a ha ha' using show ∀ j, ∃ a : ℤ_[p j], 0 < ‖a‖ ∧ ‖a‖ < r j from by
    intro j
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (hr j)
      (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (p j).2.one_lt))
    have := (p j).2.pos
    exact ⟨((p j : ℕ) : ℤ_[p j]) ^ k, by rw [norm_pow, PadicInt.norm_p]; positivity,
      by rwa [norm_pow, PadicInt.norm_p]⟩
  let g (n : Nat.Primes) := X ^ (n : ℕ)
  obtain ⟨y,hy⟩ := exists_clusterPt_of_compactSpace (Filter.map g cofinite)
  have openNear (z : ZHat) : IsOpen {w : ZHat | ∀ j, dist (w (p j)) (z (p j)) < ‖a j‖} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt ((continuous_apply _).dist continuous_const)
      continuous_const
  obtain ⟨b,hb⟩ := ZHat.denseRange_natCast.exists_mem_open
    ((openNear y).preimage (continuous_id'.add_const (2 : ZHat)))
    ⟨y - 2, by simp [ha]⟩
  let c := b + 2
  have : ∃ᶠ n in cofinite, ∀ j, dist (g n (p j)) ((c : ZHat) (p j)) < ‖a j‖ := by
    refine (@frequently_map _ _ _ g (fun w ↦ ∀ j, dist (w (p j)) ((c : ZHat) (p j)) < ‖a j‖)).mp ?_
    exact hy.frequently ((openNear _).mem_nhds (fun j ↦ by
      unfold c; rw [dist_comm, Nat.cast_add, Nat.cast_ofNat]; exact hb j))
  refine ⟨c, by unfold c; omega, ?_⟩
  apply (this.and_eventually (eventually_all.mpr fun j ↦ eventually_cofinite_ne (p j))).mono
  rintro n ⟨h,hne⟩ j
  specialize h j
  unfold g at h
  rw [Pi.pow_apply, hX, Pi.natCast_apply] at h
  obtain ⟨z,hz⟩ := neighbor (hne j).symm (hx j) (a j) c h
  exact ⟨_, hz.trans (ha' j)⟩

/-! ## Irreducibility for large n -/

variable [NumberField K] {c : ℕ}

lemma irr (hc : 1 < c) :
    ∀ᶠ n : Nat.Primes in cofinite, Irreducible (X ^ (n : ℕ) - C (c : K)) := by
  let d := Module.finrank ℚ K
  filter_upwards [primes_tendsto.eventually (eventually_ge_atTop (c ^ d))] with n hn
  refine X_pow_sub_C_irreducible_of_prime n.2 fun y hy ↦ ?_
  let m := (Algebra.norm ℚ y).num.natAbs
  have e : m ^ (n : ℕ) = c ^ d := by
    rw [← Int.natAbs_pow, ← Rat.num_pow, ← map_pow, hy, Algebra.norm_natCast,
      Rat.num_pow, Int.natAbs_pow, Rat.num_natCast, Int.natAbs_natCast]
  have hm : 1 < m :=
    (Nat.pow_lt_pow_iff_left n.2.ne_zero).mp (by
      rw [one_pow, e]
      exact one_lt_pow₀ hc Module.finrank_pos.ne')
  exact (not_le_of_gt (Nat.lt_two_pow_self (n := (n : ℕ))))
    (((Nat.pow_le_pow_left hm _).trans_eq e).trans hn)

lemma exists_radical {n : Nat.Primes} (hi : Irreducible (X ^ (n : ℕ) - C (c : K))) :
    ∃ v : SingleAlgebraicSample K, Radical v c n := by
  let f := X ^ (n : ℕ) - C (c : K)
  have : Fact (Irreducible f) := ⟨hi⟩
  have := (show Monic f from monic_X_pow_sub_C _ n.2.ne_zero).finite_adjoinRoot
  refine ⟨{ L := AdjoinRoot f
            nf := NumberField.of_module_finite K _
            z := AdjoinRoot.root f }, ?_, ?_⟩
  · change (AdjoinRoot.root f) ^ (n : ℕ) = (c : AdjoinRoot f)
    have h : aeval (AdjoinRoot.root f) (X ^ (n : ℕ) - C (c : K)) = 0 :=
      AdjoinRoot.eval₂_root f
    simpa [sub_eq_zero] using h
  · intro F _
    constructor
    · intro σ σ' h
      exact AdjoinRoot.ringHom_ext (congrArg Prod.fst h)
        (congrArg (Subtype.val ∘ Prod.snd) h)
    · rintro ⟨τ,z⟩
      have hz : eval₂ τ z.val f = 0 := by simp [f, z.property]
      exact ⟨AdjoinRoot.lift _ _ hz,
        Prod.ext (AdjoinRoot.lift_comp_of ..) (Subtype.ext (AdjoinRoot.lift_root ..))⟩

lemma cloud (lim : RadicalLimit) (hc : 1 < c)
    (n : ℕ → Nat.Primes) (hn : Tendsto (fun i ↦ (n i : ℕ)) atTop atTop)
    (hi : ∀ i, Irreducible (X ^ (n i : ℕ) - C (c : K)))
    (v : ℕ → SingleAlgebraicSample K) (hv : ∀ i, Radical (v i) c (n i)) :
    SingleSampleFilter (Filter.map v atTop) where
  neBot := inferInstance
  integral := by
    refine eventually_map.mpr (Eventually.of_forall fun i ↦ ?_)
    exact ⟨_, monic_X_pow_sub_C (c : ℤ) (n i).2.ne_zero, by
      rw [← aeval_def]; simp [(hv i).pow_eq]⟩
  small := by
    rw [eventually_map]
    filter_upwards [hn.eventually (eventually_ge_atTop c)] with i h σ
    apply le_of_pow_le_pow_left₀ (n i).2.ne_zero (by norm_num)
    rw [← norm_pow, ← map_pow, (hv i).pow_eq, map_natCast, Complex.norm_natCast]
    exact_mod_cast h.trans Nat.lt_two_pow_self.le
  dense {p} hp := by
    rw [eventually_map]
    let q := MvPolynomial.uniqueAlgEquiv K Unit p
    have hq : q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.uniqueAlgEquiv ..).injective).mpr hp
    filter_upwards [hn.eventually (eventually_gt_atTop q.natDegree)] with i h e
    have hzero : aeval (v i).z q = 0 :=
      MvPolynomial.eval₂_const_uniqueAlgEquiv.trans e
    have := natDegree_le_of_dvd (minpoly.dvd _ _ hzero) hq
    rw [← minpoly.eq_of_irreducible_of_monic (hi i), natDegree_X_pow_sub_C] at this
    · exact h.not_ge this
    · simp [(hv i).pow_eq]
    · exact monic_X_pow_sub_C _ (n i).2.ne_zero
  tendsto_ma h := tendsto_map'_iff.mpr (lim hc n hn v hv h)

end Rad

public theorem SingleSamplingExists.of_prerequisites (lim : RadicalLimit) : SingleSamplingExists := by
  intro α _ p hp x hx r hr K _ _
  obtain ⟨c,hc,freq⟩ := Rad.frequent p hp (fun j ↦ ⟨x j,(hx j).le⟩) (fun j ↦ hx j) r hr
  choose n h h' using fun i ↦
    (freq.and_eventually ((Rad.irr (K := K) hc).and
      (primes_tendsto.eventually (eventually_ge_atTop i)))).exists
  choose v hv using fun i ↦ Rad.exists_radical (h' i).1
  refine ⟨_, Rad.cloud lim hc n (tendsto_atTop_mono (fun i ↦ (h' i).2) tendsto_id)
    (fun i ↦ (h' i).1) v hv, fun j τ ↦ eventually_map.mpr (Eventually.of_forall fun i ↦ ?_)⟩
  obtain ⟨z,hz⟩ := h i j
  obtain ⟨σ,e⟩ := ((hv i).bijective ℚ_[p j]).surjective (τ,z)
  have ez : σ (v i).z = z.val := congrArg (Subtype.val ∘ Prod.snd) e
  exact ⟨σ, congrArg Prod.fst e, ez.symm ▸ hz⟩

/-! ## Tools for convergence -/

namespace Ringlet
open Polynomial

variable {c : ℕ} {n : Nat.Primes}

public def asRoot :
    Ringlet K c n ≃ ↥((X ^ (n : ℕ) - C (c : K) : K[X]).rootSet K) := Equiv.subtypeEquivRight fun x ↦ by
  rw [mem_rootSet, and_iff_right (monic_X_pow_sub_C _ n.2.ne_zero).ne_zero]
  simp [sub_eq_zero]

public scoped instance : Fintype (Ringlet K c n) :=
  Fintype.ofEquiv _ asRoot.symm

public lemma card [IsAlgClosed K] [CharZero K] (hc : 1 < c) :
    Fintype.card (Ringlet K c n) = n := by
  rw [Fintype.card_congr asRoot, card_rootSet_eq_natDegree _ (IsAlgClosed.splits _),
    natDegree_X_pow_sub_C]
  exact separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr n.2.ne_zero)
    (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hc).ne')

variable {F : Type} [NormedField F]

@[expose] public def radius (F : Type) [NormedField F] (c : ℕ) (n : Nat.Primes) : ℝ :=
  ‖(c : F)‖ ^ (((n : ℕ) : ℝ)⁻¹)

public lemma norm_eq_radius (z : Ringlet F c n) :
    ‖z.val‖ = radius F c n := by
  nth_rw 1 [← Real.pow_rpow_inv_natCast (norm_nonneg z.val) n.2.ne_zero]
  rw [radius, ← norm_pow, z.property]

public lemma radius_pos [CharZero F] (hc : 1 < c) : 0 < radius F c n :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hc).ne')) _

public lemma tendsto_radius [CharZero F] (hc : 1 < c) {m : ℕ → Nat.Primes}
    (hm : Tendsto (fun i ↦ (m i : ℕ)) atTop atTop) :
    Tendsto (fun i ↦ radius F c (m i)) atTop (𝓝 1) := by
  rw [← Real.rpow_zero ‖(c : F)‖]
  exact tendsto_const_nhds.rpow
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
    (.inl (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hc).ne')))

end Ringlet

end OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling
