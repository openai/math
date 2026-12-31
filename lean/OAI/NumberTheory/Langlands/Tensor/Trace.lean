module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Normal
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Descending modular approximation by trace
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor

namespace Gates

variable {X K L α β : Type} [Field K] [Field L] {A : Format X α} {B : Format X β}

theorem transform_apply [Finite X] [Finite α] (g : Gates A B K) (f : K →+* L)
    (t : α → K) :
    (g.transform (fun _ => f)).apply (f ∘ t) = f ∘ g.apply t := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite X
  funext b
  simp [apply, coeff, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]

theorem Boolean.descend {g : Gates A B L} (h : g.Boolean) (f : K →+* L) :
    ∃ k : Gates A B K, k.Boolean ∧ k.transform (fun _ => f) = g := by
  classical
  refine ⟨g.transform (fun _ x => if x = 0 then 0 else 1), ?_, ?_⟩
  · intro x b a
    rw [transform_val]
    split
    · exact .inl rfl
    · exact .inr rfl
  · ext x b a
    rcases h x b a with e|e <;> simp [e]

end Gates

namespace Modular

open Filter

variable {X K α β : Type} [Field K] [NumberField K]

variable {b c : ℝ} {x : K}

theorem Denom.trace (h : Denom x b) : Denom (Algebra.trace ℚ K x) b := by
  rw [Denom, ← smul_eq_mul, ← map_smul]
  apply Algebra.isIntegral_trace
  rwa [Algebra.smul_def, map_zpow₀, map_ofNat]

theorem Arch.trace (h : Arch x b) (size : Fits (K →ₐ[ℚ] ℂ) c) :
    Arch (Algebra.trace ℚ K x) (c+b) := by
  intro σ
  have : σ = algebraMap ℚ ℂ := Subsingleton.elim _ _
  rw [this, trace_eq_sum_embeddings]
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun f _ => h f.toRingHom).trans (size.total b))

theorem Error.trace (h : Error x b) (hc : 0 ≤ c) (size : Fits (K →ₐ[ℚ] ℂ) c) :
    Error (Algebra.trace ℚ K x) (c+b) := by
  obtain ⟨y, hy, h⟩ := h
  exact ⟨_, hy.trace.mono (by linarith), by rw [← map_sub]; exact h.trace size⟩

variable [Finite X] [Finite β] {A : Format X α} {B : Format X β}

theorem Rank.trace {t : α → K} {u : β → ℚ}
    (h : Rank A t B (algebraMap ℚ K ∘ u) b) :
    Rank A (Algebra.trace ℚ K ∘ t) B u b := by
  obtain ⟨ι, _, g, z, hf, hg, rfl⟩ := h
  choose k hk eq using fun i => (hg i).descend (algebraMap ℚ K)
  refine ⟨ι, inferInstance, k, Algebra.trace ℚ K ∘ z, hf, hk, ?_⟩
  funext a
  simp only [Function.comp_apply, Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← eq i, Gates.transform_apply, Function.comp_apply, mul_comm (z i),
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem SoftRank.trace {t : α → K} {u : β → ℚ} {r : ℝ}
    (h : SoftRank A t B (algebraMap ℚ K ∘ u) b r)
    (hc : 0 ≤ c) (size : Fits (K →ₐ[ℚ] ℂ) c) :
    SoftRank A (Algebra.trace ℚ K ∘ t) B u (c+b) r := by
  obtain ⟨v, hr, hd⟩ := h
  refine ⟨_, hr.trace, fun i => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← map_sub]
  exact (hd i).trace hc size

private theorem tpow_cast (K : Type) [Field K] [NumberField K] (t : α → ℚ) (n : ℕ) :
    tpow (algebraMap ℚ K ∘ t) n = algebraMap ℚ K ∘ tpow t n := by
  funext i
  simp [tpow, tpi, finprod_eq_prod_of_fintype]

/-- Trace brings in one factor of the degree. Add more degree factors
afterwards to pertain to the nth power, avoiding any division. -/
theorem SoftRate.trace {t : α → ℚ} {u : β → ℚ}
    (h : SoftRate A (algebraMap ℚ K ∘ t) B (algebraMap ℚ K ∘ u)) :
    SoftRate A ((Module.finrank ℚ K : ℚ) • t) B u := by
  let d : ℚ := Module.finrank ℚ K
  have hint : IsIntegral ℤ d := by
    rw [← denom_zero_cost, denom_rat]
    exact ⟨Module.finrank ℚ K, by simp [d]⟩
  obtain ⟨b, hb, bit⟩ := exists_bits (fun _ : Unit => d) (fun _ => hint)
  obtain ⟨c, hc, size⟩ := exists_fits (K →ₐ[ℚ] ℂ)
  intro p hp ε hε
  filter_upwards [h (b+c+p) (by positivity) ε hε, eventually_ge_atTop 1] with n hn hn'
  rw [tpow_cast, tpow_cast] at hn
  obtain ⟨v, hr, he⟩ := hn.trace hc size
  let z := d^(n-1)
  refine ⟨_, hr.smul z, fun i => ?_⟩
  have f := ((bit ()).pow (n-1)).mul_error (he i)
  rw [Function.comp_apply, Function.comp_apply, Algebra.trace_algebraMap, nsmul_eq_mul,
    mul_sub, ← mul_assoc] at f
  have eq : d^(n-1) * d = d^n := by rw [← pow_succ, Nat.sub_add_cancel hn']
  erw [eq] at f
  rw [tpow_smul]
  apply f.mono
  rw [Nat.cast_sub hn']
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  nlinarith


variable [Nonempty X] [Finite α] {t : α → ℚ} {u : β → ℚ}

private theorem full_rat (ha : A.IsFull) (hb : B.IsFull)
    (h : Modular (Test.mk A (algebraMap ℚ K ∘ t)) (Test.mk B (algebraMap ℚ K ∘ u))) :
    Modular (Test.mk A t) (Test.mk B u) := by
  obtain ⟨d, hd, _, hint⟩ := clear u
  have e : Equi (Test.mk B (algebraMap ℚ K ∘ u))
      (Test.mk B (algebraMap ℚ K ∘ (d • u))) := by
    have eq : algebraMap ℚ K ∘ (d • u) =
        algebraMap ℚ K d • (algebraMap ℚ K ∘ u) := by ext; simp
    rw [eq]
    exact .scale _ _ ((map_ne_zero _).mpr hd)
  have p : (Module.finrank ℚ K : ℚ) ≠ 0 := by
    exact_mod_cast Module.finrank_pos.ne'
  apply ((Equi.scale A t p).modular (.scale B u hd)).mpr
  have r := relation (((Equi.refl _).modular e).mp h)
  exact (r.soft.trace.relation hint).modular ha hb

omit [Nonempty X] [Finite α] in
private theorem cast_pad :
    pad A.encode (algebraMap ℚ K ∘ t) = algebraMap ℚ K ∘ pad A.encode t := by
  funext i
  by_cases h : i ∈ Set.range A.encode
  · obtain ⟨a, rfl⟩ := h
    simp [pad_apply A.encodes_encode.injective]
  · simp [pad_zero _ h]

theorem rational
    (h : Modular (Test.mk A (algebraMap ℚ K ∘ t)) (Test.mk B (algebraMap ℚ K ∘ u))) :
    Modular (Test.mk A t) (Test.mk B u) := by
  rw [A.encodes_encode.mk, B.encodes_encode.mk, cast_pad, cast_pad] at h
  rw [A.encodes_encode.mk, B.encodes_encode.mk]
  exact full_rat (Format.isFull_legs _) (Format.isFull_legs _) h

end Modular
end OAI.NumberTheory.Langlands.Tensor
