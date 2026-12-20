module
public import OAI.NumberTheory.RankCircuits.XL.North.Drip
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Overfield API, including discrete valuation on finite extensions of snow. -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

open IntermediateField Module

@[expose] def Uniformizer (K : Subfield ℂ) (z : ℂ) : Prop :=
  z ∈ K ∧ z ≠ 0 ∧ v p z < 1 ∧ ∀ x ∈ K, v p x < 1 → v p x ≤ v p z

lemma uniformizer_snow : Uniformizer p (snow p) (p : ℕ) := by
  refine ⟨natCast_mem _ _, (v p).pos_iff.mp (v_p_pos p), v_p_lt_one p,
    fun x hx h => ?_⟩
  obtain rfl | h0 := eq_or_ne x 0
  · rw [map_zero]; exact (v_p_pos p).le
  obtain ⟨z,hz,e⟩ := approx_snow p hx ((v p).pos h0)
  rw [v_p_norm, ← v_close p e, v_pour]
  exact unram_bound hz (by rwa [← v_pour, v_close p e])

lemma Uniformizer.pow {p : Nat.Primes} {K : Subfield ℂ} {z x : ℂ}
    (hz : Uniformizer p K z) (hx : x ∈ K) (h0 : x ≠ 0) (h : v p x ≤ 1) :
    ∃ n : ℕ, v p x = v p z ^ n := by
  have xp := (v p).pos h0
  have zp := (v p).pos hz.2.1
  have ex : ∃ n : ℕ, v p z ^ n ≤ v p x := by
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one xp hz.2.2.1
    exact ⟨n,hn.le⟩
  generalize e : Nat.find ex = n
  have hn := Nat.find_spec ex
  rw [e] at hn
  refine ⟨n, le_antisymm ?_ hn⟩
  cases n with
  | zero => simpa
  | succ n =>
    by_contra! lt
    have hi := hz.2.2.2 _ (K.div_mem (K.pow_mem hz.1 (n+1)) hx)
    rw [map_div₀, map_pow, div_lt_one xp, div_le_iff₀ xp] at hi
    apply Nat.find_min ex (m := n) (by omega)
    exact le_of_mul_le_mul_left (by simpa [pow_succ'] using hi lt) zp

lemma Uniformizer.zpow {p : Nat.Primes} {K : Subfield ℂ} {z x : ℂ}
    (hz : Uniformizer p K z) (hx : x ∈ K) (h0 : x ≠ 0) :
    ∃ n : ℤ, v p x = v p z ^ n := by
  rcases le_total (v p x) 1 with h|h
  · obtain ⟨n,e⟩ := hz.pow hx h0 h
    exact ⟨n,by simpa⟩
  · obtain ⟨n,e⟩ := hz.pow (K.inv_mem hx) (inv_ne_zero h0)
      (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
    exact ⟨-(n : ℤ), by rw [zpow_neg, zpow_natCast, ← e, map_inv₀, inv_inv]⟩

section finite
variable (F : IntermediateField (snow p) ℂ) [FiniteDimensional (snow p) F]

lemma complete_finite : Complete p F.toSubfield :=
  (total_transfer _ (v_nonarch p) (complete_snow p) (v_big p)).2 F

lemma snow_norm {x : ℂ} (hx : x ∈ F) :
    ∃ y ∈ snow p, v p y = v p x ^ finrank (snow p) F := by
  let a : F := ⟨x,hx⟩
  have h (σ : F →ₐ[snow p] ℂ) : v p (σ a) = v p x := by
    let g := AlgEquiv.ofBijective (σ.liftNormal ℂ) (AlgHom.normal_bijective _ _ ℂ _)
    have he : g x = σ a := σ.liftNormal_commutes ℂ a
    rw [← he]
    exact (total_transfer _ (v_nonarch p) (complete_snow p) (v_big p)).1 g x
  let b := Algebra.norm (snow p) a
  refine ⟨algebraMap (snow p) ℂ b,b.2,?_⟩
  unfold b
  rw [Algebra.norm_eq_prod_embeddings, map_prod]
  simp [h, AlgHom.card]

lemma exists_uniformizer_finite : ∃ z, Uniformizer p F.toSubfield z := by
  classical
  let d := finrank (snow p) F
  have dn : d ≠ 0 := finrank_pos.ne'
  have ex : ∃ n : ℕ, ∃ z ∈ F, v p z < 1 ∧ v p z ^ d = v p (p : ℕ) ^ n :=
    ⟨d,_,F.natCast_mem _,v_p_lt_one p,rfl⟩
  obtain ⟨z,hz,lt,e⟩ := Nat.find_spec ex
  refine ⟨z,hz,?_,lt,fun x hx h => ?_⟩
  · rintro rfl
    rw [map_zero, zero_pow dn] at e
    exact (pow_pos (v_p_pos p) _).ne e
  obtain rfl | h0 := eq_or_ne x 0
  · rw [map_zero]; exact (v p).nonneg _
  obtain ⟨y,hy,ey⟩ := snow_norm p F hx
  obtain ⟨m,hm⟩ := (uniformizer_snow p).pow hy
    ((v p).pos_iff.mp (by rw [ey]; exact pow_pos ((v p).pos h0) _))
    (by rw [ey]; exact pow_le_one₀ ((v p).nonneg _) h.le)
  have exx : v p x ^ d = v p (p : ℕ) ^ m := ey.symm.trans hm
  apply le_of_pow_le_pow_left₀ dn ((v p).nonneg _)
  rw [e, exx]
  exact pow_le_pow_of_le_one (v_p_pos p).le (v_p_lt_one p).le
    (Nat.find_min' ex ⟨x,hx,h,exx⟩)

lemma uniformizer_of_pow {z : ℂ} (hz : z ∈ F) {n : ℕ} (hn : finrank (snow p) F ≤ n)
    (e : v p z ^ n = v p (p : ℕ)) : Uniformizer p F.toSubfield z := by
  have d : 0 < finrank (snow p) F := finrank_pos
  have n0 := (d.trans_le hn).ne'
  refine ⟨hz,?_,?_,fun x hx h => ?_⟩
  · rintro rfl
    rw [map_zero, zero_pow n0] at e
    exact (v_p_pos p).ne e
  · by_contra! h
    exact (v_p_lt_one p).not_ge (e ▸ one_le_pow₀ h)
  obtain ⟨y,hy,ey⟩ := snow_norm p F hx
  have lt : v p y < 1 := ey.symm ▸ pow_lt_one₀ ((v p).nonneg _) h d.ne'
  apply le_of_pow_le_pow_left₀ n0 ((v p).nonneg _)
  rw [e]
  refine (pow_le_pow_of_le_one ((v p).nonneg _) h.le hn).trans ?_
  rw [← ey]
  exact (uniformizer_snow p).2.2.2 _ hy lt

end finite

lemma snow_adjoin (s : Set ℂ) :
    snow p ⊔ Subfield.closure s = (adjoin (snow p) s).toSubfield := by
  have : Set.range (algebraMap (snow p) ℂ) = ↑(snow p) := Subtype.range_val
  rw [adjoin_toSubfield, this, Subfield.closure_union, Subfield.closure_eq]

lemma complete_adjoin {s : Set ℂ} (h : s.Finite) :
    Complete p (snow p ⊔ Subfield.closure s) := by
  rw [snow_adjoin]
  have := h.fintype
  have : FiniteDimensional (snow p) (adjoin (snow p) s) :=
    finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  exact complete_finite p _

lemma exists_uniformizer_adjoin {s : Set ℂ} (h : s.Finite) :
    ∃ z, Uniformizer p (snow p ⊔ Subfield.closure s) z := by
  rw [snow_adjoin]
  have := h.fintype
  have : FiniteDimensional (snow p) (adjoin (snow p) s) :=
    finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  exact exists_uniformizer_finite ..

open Polynomial

lemma v_pow_primitive {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : IsPrimitiveRoot z ((p : ℕ)^n)) :
    v p (z-1) ^ Nat.totient ((p : ℕ)^n) = v p (p : ℕ) := by
  obtain ⟨x,rfl⟩ := descends QB
    (hz.isIntegral (pow_pos p.2.pos _)).tower_top.isAlgebraic
  have hx := IsPrimitiveRoot.of_map_of_injective hz arch.injective
  change v p (arch x - 1) ^ _ = _
  rw [← map_one arch, ← map_sub, v_arch, map_sub, map_one, v_p_norm]
  exact primitive_norm_pow p hn (hx.map_of_injective (via p).injective)

lemma uniformizer_cycl {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : IsPrimitiveRoot z ((p : ℕ)^n)) :
    Uniformizer p (snow p ⊔ Subfield.closure {z}) (z-1) := by
  rw [snow_adjoin]
  have hi : IsIntegral (snow p) z := Algebra.IsIntegral.isIntegral z
  have := adjoin.finiteDimensional hi
  refine uniformizer_of_pow p _ (sub_mem (mem_adjoin_simple_self _ z) (one_mem _))
    ?_ (v_pow_primitive p hn hz)
  rw [adjoin.finrank hi, ← natDegree_cyclotomic _ (snow p)]
  apply natDegree_le_natDegree
  apply minpoly.min _ _ (cyclotomic.monic ..)
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact hz.isRoot_cyclotomic (pow_pos p.2.pos _)
