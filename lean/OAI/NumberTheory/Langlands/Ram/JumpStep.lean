module

public import OAI.NumberTheory.Langlands.Ram.High
import OAI.NumberTheory.Langlands.Ram.Relative
import OAI.NumberTheory.Langlands.Ram.PairGenerator
import OAI.NumberTheory.Langlands.LocalFieldFinite
import OAI.NumberTheory.Langlands.LocalFieldMonogenicity
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import Mathlib.Algebra.CharP.Lemmas

/-!
# Constructing upper jumps

The polynomial X^q+aX-π for q a residue-characteristic power gives
a total extension. All roots have the same pair distance by binomial
expansion if a has valuation in [1, ord(p)]. Thus a single jump with
a large orbit right up to and including the jump.

This is akin to climbing a Lubin-Tate tower but we need no group law,
Galois property or reciprocity calculation.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology


private lemma perturb {L : Type} [NormedField L] [IsUltrametricDist L]
    {x y : L} (h : ‖y‖ < ‖x‖) : ‖x+y‖ = ‖x‖ := by
  have h₂ := IsUltrametricDist.norm_add_le_max (x+y) (-y)
  rw [add_neg_cancel_right,norm_neg,le_max_iff] at h₂
  have h₁ := IsUltrametricDist.norm_add_le_max x y
  rw [max_eq_left h.le] at h₁
  exact le_antisymm h₁ (h₂.resolve_right h.not_ge)

open IntermediateField Polynomial

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private lemma exists_root (n : ℕ) (hn : 1 < n) (a : K) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (_ : IsUltrametricDist L)
      (_ : NormedAlgebra K L), Module.finrank K L ≤ n ∧
        ∃ x : L, x ^ n + algebraMap K L a * x = algebraMap K L (uniformizer K) := by
  let P : Polynomial K := X^n + C a * X - C (uniformizer K : K)
  have hd₁ : (X^n + C a * X).natDegree = n := by
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    apply lt_of_le_of_lt natDegree_mul_le
    simpa using hn
  have hd : P.natDegree = n := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt,hd₁]
    rw [hd₁,natDegree_C]
    omega
  have hn' : P ≠ 0 := fun h ↦ by rw [h,natDegree_zero] at hd; omega
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgClosure K) P (by
    rw [degree_eq_natDegree hn',hd]
    exact_mod_cast (show n ≠ 0 by omega))
  have hi : IsIntegral K x := Algebra.IsIntegral.isIntegral _
  have := adjoin.finiteDimensional hi
  refine ⟨K⟮x⟯, inferInstance, inferInstance, inferInstance, inferInstance, ?_,
    ⟨x,mem_adjoin_simple_self K x⟩, ?_⟩
  · rw [adjoin.finrank hi, ← hd]
    exact natDegree_le_of_dvd (minpoly.dvd K x hx) hn'
  · apply Subtype.ext
    unfold P at hx
    rw [map_sub, sub_eq_zero, map_add, map_pow, aeval_X, map_mul,
      aeval_X, aeval_C, aeval_C] at hx
    exact hx

lemma exists_trinomial (n : ℕ) (hn : 1 < n) (a : K) (ha : ‖a‖ ≤ ‖(uniformizer K : K)‖) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (_ : IsUltrametricDist L)
      (_ : NormedAlgebra K L),
      ramIndex K L = n ∧ resDegree K L = 1 ∧
      ∃ x : L, IsUnif x ∧ x ^ n + algebraMap K L a * x = algebraMap K L (uniformizer K) := by
  obtain ⟨L,_,_,_,_,hd,x,hx⟩ := exists_root K n hn a
  have hπ := norm_uniformizer_lt_one K
  have hp : 0 < ‖(uniformizer K : K)‖ := norm_pos_iff.mpr (uniformizer K).ne_zero
  have hs : ‖x‖ < 1 := by
    by_contra! h
    have h' : ‖x‖ ≤ ‖x‖ ^ n := by simpa using pow_le_pow_right₀ h hn.le
    have lt : ‖algebraMap K L a * x‖ < ‖x ^ n‖ := by
      rw [norm_mul,norm_algebraMap',norm_pow]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_left (by linarith) (ha.trans_lt hπ)) h'
    have k := perturb lt
    rw [hx,norm_algebraMap',norm_pow] at k
    linarith
  have eq : ‖algebraMap K L (uniformizer K)‖ = ‖x ^ n‖ := by
    rw [eq_sub_of_add_eq hx,sub_eq_add_neg]
    refine (perturb ?_).symm
    rw [norm_neg,norm_mul,norm_algebraMap',norm_algebraMap']
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha (norm_nonneg x))
      (mul_lt_of_lt_one_right hp hs)
  have hx0 : x ≠ 0 := by
    intro e
    rw [norm_algebraMap', e, zero_pow (by omega), norm_zero] at eq
    exact hp.ne' eq
  rw [← ord_eq_ord, ord_algebraMap_uniformizer, AddValuation.map_pow, ← coe_ordInt hx0,
    ← WithTop.coe_nsmul] at eq
  have hi : (ramIndex K L : ℤ) = n * ordInt x := by
    apply WithTop.coe_eq_coe.mp
    simpa [nsmul_eq_mul] using eq
  have hz : 0 < ordInt x := by
    apply WithTop.coe_lt_coe.mp
    simpa [coe_ordInt hx0,ord_pos] using hs
  have hle : n ≤ ramIndex K L := by
    have : (n : ℤ) ≤ ramIndex K L := by
      rw [hi]; exact le_mul_of_one_le_right (by omega) (by omega)
    exact_mod_cast this
  rw [← ramIndex_mul_resDegree] at hd
  have he := le_antisymm ((Nat.le_mul_of_pos_right _ (resDegree_pos K L)).trans hd) hle
  have hf : resDegree K L = 1 := by
    apply le_antisymm _ (resDegree_pos K L)
    exact le_of_mul_le_mul_left (by simpa [he] using hd) (show 0 < n by omega)
  refine ⟨L,_,_,_,_,he,hf,x,?_,hx⟩
  have ho : ordInt x = 1 := mul_left_cancel₀ (show (n:ℤ) ≠ 0 by omega) (by rw [← hi,he,mul_one])
  rw [IsUnif, ← coe_ordInt hx0,ho]; rfl

private lemma displacement {M : Type} [NormedField M] [IsUltrametricDist M]
    {p q k : ℕ} (hp : p.Prime) (hk : q = p^k)
    {x y a : M} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y)
    (h : x^q + a*x = y^q + a*y)
    (ha : ‖(p : M)‖ ≤ ‖a‖) (ha' : 0 < ‖a‖) :
    ‖(x-y)^(q-1)‖ = ‖a‖ := by
  let X : integers M := ⟨x,hx.le⟩
  let Y : integers M := ⟨y,hy.le⟩
  obtain ⟨z,hz⟩ := exists_add_pow_prime_pow_eq hp (X-Y) Y k
  rw [sub_add_cancel, ← hk] at hz
  have hz' : x^q = (x-y)^q + y^q + p*(x-y)*y*(z:M) := by
    simpa using congrArg Subtype.val hz
  have hq : q-1+1 = q := Nat.sub_add_cancel (hk ▸ pow_pos hp.pos _)
  have eq : (x-y)^(q-1) = -(a + p*y*(z:M)) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    rw [← pow_succ, hq]
    linear_combination h - hz'
  rw [eq,norm_neg]
  apply perturb
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (show ‖(z:M)‖ ≤ 1 from z.prop)).trans_lt
    ((mul_le_mul_of_nonneg_right ha (norm_nonneg y)).trans_lt (mul_lt_of_lt_one_right ha' hy))

section

variable (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [NormedAlgebra K L]

private lemma jump_pair (hf : resDegree K L = 1) {p q k : ℕ} (hp : p.Prime) (hk : q = p^k)
    (hq : 1 < q)
    {a : K} (ha : ‖(p : K)‖ ≤ ‖a‖) {E : ℝ} (hE : depth K a = ↑E)
    {π : L} (hπ : IsUnif π)
    (h : π ^ q + algebraMap K L a * π = algebraMap K L (uniformizer K))
    (f g : L →ₐ[K] AlgClosure K) (hne : f ≠ g) :
    pair K f g = ↑(E / ((q:ℝ) - 1)) := by
  have eq : pair K f g = depth K (f π - g π) :=
    pair_gen K _ _ (IntegralGen.total hf (π := ⟨π,hπ.mem_integers⟩) hπ)
  have hd : f π ≠ g π := by
    intro e
    rw [e, sub_self, depth_zero,pair_eq_top_iff] at eq
    exact hne eq
  have hs (u : L →ₐ[K] AlgClosure K) : ‖u π‖ < 1 := by
    rw [emb_norm]
    exact hπ.norm_lt_one
  have hr (u : L →ₐ[K] AlgClosure K) : (u π)^q + algebraMap K _ a * u π =
      algebraMap K _ (uniformizer K) := by
    simpa only [map_add,map_pow,map_mul,u.commutes] using congrArg u h
  have hv : depth K ((f π - g π)^(q-1)) = ↑E := by
    rw [← hE, ← depth_algebraMap K (AlgClosure K) a, depth_eq_depth]
    apply displacement hp hk (hs f) (hs g) hd ((hr f).trans (hr g).symm)
    · rw [← map_natCast (algebraMap K (AlgClosure K)) p, norm_algebraMap',norm_algebraMap']
      exact ha
    · rw [norm_algebraMap', norm_pos_iff]
      intro e
      rw [e,depth_zero] at hE
      exact WithTop.coe_ne_top hE.symm
  have hq' : (0:ℝ) < q - 1 := sub_pos.mpr (by exact_mod_cast hq)
  rw [depth_pow, depth_of_ne_zero K (sub_ne_zero.mpr hd), ← WithTop.coe_nsmul,
    WithTop.coe_eq_coe, nsmul_eq_mul, Nat.cast_sub hq.le, Nat.cast_one] at hv
  rw [eq, depth_of_ne_zero K (sub_ne_zero.mpr hd), WithTop.coe_eq_coe,
    eq_div_iff hq'.ne', mul_comm]
  exact hv

lemma of_single_contact (hf : resDegree K L = 1)
    {b : ℝ} (hb : -1 < b)
    (hd : ∀ f g : L →ₐ[K] AlgClosure K, f ≠ g →
      pair K f g = ↑((b+1) / ramIndex K L)) :
    psi K L b = b ∧ upperSize K L b = ramIndex K L ∧ Ended K L b := by
  have := LocalFld.finiteDimensional K L
  let f : L →ₐ[K] AlgClosure K := IsAlgClosed.lift
  have hc : Fintype.card (L →ₐ[K] AlgClosure K) = ramIndex K L := by
    rw [AlgHom.card, ← ramIndex_mul_resDegree, hf,mul_one]
  have he : (0:ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  have hp (g) : ↑((b+1) / ramIndex K L) ≤ pair K f (g : L →ₐ[K] AlgClosure K) := by
    by_cases h : f = g
    · rw [h,pair_self]; exact le_top
    · exact (hd _ _ h).ge
  have k : phi K L b = b := by
    have heq (g : L →ₐ[K] AlgClosure K) :
        clip ((b+1) / ramIndex K L) (pair K f g) = (b+1) / ramIndex K L := by
      rw [← WithTop.coe_eq_coe, coe_clip, min_eq_left (hp g)]
    rw [phi_relative]
    apply add_right_cancel (b := 1)
    rw [relative_sum f hb.le, Finset.sum_congr rfl (fun g _ ↦ heq g),
      Finset.sum_const, Finset.card_univ, hc,nsmul_eq_mul,mul_div_cancel₀ _ he.ne']
  have ks : psi K L b = b := (phi K L).injective ((phi_psi K L b).trans k.symm)
  refine ⟨ks,?_,fun s hs ↦ ?_⟩
  · rw [upperSize_card f hb,height_add_one, ks]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv hp)).trans (by simp [hc])
  · rw [upperSize_card f (hb.trans hs)]
    have hs' : (b+1) / ramIndex K L < height K L (s+1) := by
      simpa only [height_add_one,ks] using (height_strictMono K L (add_lt_add_left hs 1))
    have heq (g : L →ₐ[K] AlgClosure K) :
        ↑(height K L (s+1)) ≤ pair K f g ↔ g = f := by
      by_cases e : f = g
      · simp [e]
      · rw [hd _ _ e, WithTop.coe_le_coe]
        exact iff_of_false hs'.not_ge (Ne.symm e)
    exact (Nat.card_congr (Equiv.subtypeEquivRight heq)).trans Nat.card_unique

end

theorem exists_jump_step {p q k : ℕ} (hp : p.Prime) (hk : q = p^k) (hq : 1 < q)
    (a : K) (ha : ‖(p : K)‖ ≤ ‖a‖) {E : ℝ} (hE : depth K a = ↑E) (he : 1 ≤ E)
    (b : ℝ) (hb : b+1 = q * E / ((q:ℝ)-1)) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (_ : IsUltrametricDist L)
      (_ : NormedAlgebra K L),
      ramIndex K L = q ∧ psi K L b = b ∧ upperSize K L b = q ∧ Ended K L b := by
  have hs : ‖a‖ ≤ ‖(uniformizer K : K)‖ := by
    rw [← depth_le_depth K, depth_uniformizer,hE]
    exact WithTop.coe_le_coe.mpr he
  obtain ⟨L,_,_,_,_,hd,hf,π,hπ,h⟩ := exists_trinomial K q hq a hs
  refine ⟨L,_,_,_,inferInstance,hd,?_⟩
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hq₁ : (0:ℝ) < q := by linarith
  have hb' : -1 < b := by
    have : 0 < b + 1 := hb.symm ▸ div_pos (mul_pos hq₁ (by linarith)) (by linarith)
    linarith
  rw [← hd]
  apply of_single_contact K L hf hb'
  intro f g hfg
  rw [jump_pair K L hf hp hk hq ha hE hπ h f g hfg, hb,hd,
    div_right_comm, mul_div_cancel_left₀ _ hq₁.ne']

end OAI.NumberTheory.Langlands.Ram
