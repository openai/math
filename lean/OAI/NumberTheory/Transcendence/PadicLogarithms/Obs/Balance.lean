module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Statement
public import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Clearing a whole sample

To exploit joint heights without paying for each sample separately
at finite places we may scale each sample to integrality, also bounding
the archimedean cost of the multiplier. Take high powers before the
geometry-of-numbers argument to get uniformity. We use direct boxes in
an integral basis. Work in an algebraic closure with the adelic pricing
by embeddings of the shared arithmetic transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Obs

open NumberField Arith Real

variable {K : Type} [Field K] [NumberField K]

lemma ideal_box (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ (M : ℕ),
      Ideal.absNorm I < (M+1)^Module.finrank ℚ K →
      ∃ a : 𝓞 K, a ∈ I ∧ a ≠ 0 ∧ ∀ σ : K →+* ℂ, ‖σ a‖ ≤ C*M := by
  let B := Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)
  let span (σ : K →+* ℂ) := ∑ i, ‖σ (B i)‖
  obtain ⟨C,hC⟩ := (Set.finite_range span).bddAbove
  refine ⟨C+C, fun I hI M hM => ?_⟩
  have : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero
    (show Ideal.absNorm I ≠ 0 from mt Ideal.absNorm_eq_zero_iff.mp hI)
  let mapZ (x : Fin (Module.finrank ℚ K) → Fin (M+1)) :=
    B.equivFun.symm (fun i => (x i).val)
  have inj : Function.Injective mapZ := fun _ _ h => by
    have g := B.equivFun.symm.injective h
    exact funext fun i => Fin.ext (Int.ofNat_inj.mp (congrFun g i))
  have bad : ¬Function.Injective (Ideal.Quotient.mk I ∘ mapZ) := by
    intro hc
    have h := Nat.card_le_card_of_injective _ hc
    rw [Nat.card_fun, Nat.card_fin, Nat.card_fin] at h
    exact hM.not_ge h
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,hxy,hn⟩ := bad
  refine ⟨mapZ x - mapZ y, Ideal.Quotient.eq.mp hxy, sub_ne_zero.mpr (fun h => hn (inj h)), fun σ => ?_⟩
  have bound (z) : ‖σ (mapZ z)‖ ≤ C*M := by
    simp only [mapZ, Module.Basis.equivFun_symm_apply]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC (Set.mem_range_self σ))
      (Nat.cast_nonneg _))
    simp [span, Finset.sum_mul, zsmul_eq_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_mul, Complex.norm_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (z i).isLt))
      (norm_nonneg _)
  simpa [add_mul] using (norm_sub_le (σ (mapZ x)) (σ (mapZ y))).trans
    (add_le_add (bound x) (bound y))

variable {I : Type} {z : I → K}

omit [NumberField K] in
lemma denom_power (n : ℕ) (a : 𝓞 K) (ha : a ∈ denom z ^ n) (i : I) :
    IsIntegral ℤ ((a : K) * z i ^ n) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, mul_one]
    exact a.prop
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [pow_succ]
      change IsIntegral ℤ ((x:K) * y * _)
      rw [mul_mul_mul_comm]
      exact (ih x hx).mul (hy i)
    · intro x y hx hy
      simpa [add_mul] using hx.add hy

variable {L : Type} [Field L]

/-- An integral scaling. -/
structure Scale (ι : K →+* L) (z : I → K) (H : ℝ) where
  val : L
  nz : val ≠ 0
  integral : IsIntegral ℤ val
  arch (σ : L →+* ℂ) : ‖σ val‖ ≤ (2:ℝ)^(H+1)
  clears (i : I) : IsIntegral ℤ (val * ι (z i))

theorem Height.scale [Finite I] [IsAlgClosed L] {H : ℝ}
    (hz : Height z H) (ι : K →+* L) : Nonempty (Scale ι z H) := by
  let d := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  let N := Ideal.absNorm (denom z)
  have hd0 := denom_ne_bot z
  have hN : 0 < N := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hd0)
  have hN' : (N : ℝ) ≤ ((2:ℝ)^H)^d := by
    rw [← rpow_mul_natCast (by norm_num), ← logb_le_iff_le_rpow (by norm_num) (by positivity)]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < d)).mp hz.clears
  obtain ⟨C,hC⟩ := ideal_box K
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max C 1) (by norm_num : (1:ℝ)<2)
  have hk' : 0 < k := Nat.pos_of_ne_zero (by
    intro e
    rw [e,pow_zero] at hk
    exact hk.not_ge (le_max_right ..))
  let n := k*d
  have hn : 0 < n := Nat.mul_pos hk' hd
  obtain ⟨a,ha,hne,hs⟩ := hC (denom z ^ n) (pow_ne_zero _ hd0) (N^k)
    (by rw [map_pow,pow_mul]; exact pow_lt_pow_left₀ (Nat.lt_succ_self _) (Nat.zero_le _) hd.ne')
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (ι a) hn
  refine ⟨⟨u, ?_, IsIntegral.of_pow hn ?_, ?_, ?_⟩⟩
  · intro he
    have g : ι a ≠ 0 := by simpa using hne
    exact g (by rw [← hu, he, zero_pow hn.ne'])
  · rw [hu]
    exact (show IsIntegral ℤ (a : K) from a.prop).map ι.toIntAlgHom
  · intro σ
    apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
    rw [← norm_pow, ← map_pow, hu]
    apply (hs (σ.comp ι)).trans
    rw [rpow_add_one (by norm_num), mul_comm ((2:ℝ)^H), mul_pow, Nat.cast_pow]
    refine mul_le_mul ((le_max_left C 1).trans (hk.le.trans ?_)) ?_
      (by positivity) (by positivity)
    · exact pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right k hd)
    · rw [show n = d*k from Nat.mul_comm .., pow_mul]
      exact pow_le_pow_left₀ (by positivity) hN' _
  · intro i
    apply IsIntegral.of_pow hn
    rw [mul_pow, hu, ← map_pow, ← map_mul]
    exact (denom_power n a ha i).map ι.toIntAlgHom

end OAI.NumberTheory.Transcendence.PadicLogarithms.Obs
