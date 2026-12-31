module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Chime
public import OAI.NumberTheory.Langlands.CoreArchAPI
public import OAI.NumberTheory.Langlands.Param.TimeTrivial

import OAI.NumberTheory.Langlands.Param.TimeTrivialBasic
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.Param.ArchWeights

/-!
# Enlargement of the row Start with an L-algebraic unitary parameter
over ℚ. We can start directly with the row (not dualize). Time triviality
is already known; use the representation on the compact part. Enlarge
it by symmetrization under duals and tensoring against a quadratic
regular representation for the Meridian mask. This yields the hypotheses
for the heights mission (and arch geometry).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

open Langlands

open _root_.NumberField Langlands.GlobalLanglandsGroup Canvas Langlands.ArchBlock
open scoped ComplexConjugate

private lemma weight (a : ℤ × ℂ) (hi : LIntegral a) (ha : a.2 = 0) :
    ∃ m : ℤ, ∀ z : ℂˣ, weightChar a z = ((z : ℂ) / conj (z : ℂ)) ^ m := by
  obtain ⟨m, hm⟩ := hi
  rw [ha, zero_add, div_eq_iff (by norm_num)] at hm
  have e : a.1 = m * 2 := by exact_mod_cast hm
  refine ⟨m, fun z => ?_⟩
  rw [weightChar, ha, e, zero_mul, Complex.exp_zero, mul_one, mul_comm m,
    zpow_mul, zpow_ofNat, div_pow,
    ← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj,
    sq (z : ℂ), mul_div_mul_left _ _ z.ne_zero]

private lemma weights (s : Multiset (ℤ × ℂ)) (hi : ∀ a ∈ s, LIntegral a)
    (ha : ∀ a ∈ s, a.2 = 0) :
    ∃ (n : ℕ) (_ : n = s.card) (m : Fin n → ℤ),
      ∀ z : ℂˣ, (s.map (fun a => weightChar a z)).sum =
        ∑ k, ((z : ℂ) / conj (z : ℂ)) ^ m k := by
  induction s using Multiset.induction with
  | empty => exact ⟨0, rfl, 0, by simp⟩
  | @cons a s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hi ha
    obtain ⟨n, hn, m, hm⟩ := ih hi.2 ha.2
    obtain ⟨k, hk⟩ := weight a hi.1 ha.1
    exact ⟨n+1, by rw [hn, Multiset.card_cons], Fin.cons k m, by simp [hm, hk, Fin.sum_univ_succ]⟩

private lemma sign {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (H : OpenSubgroup K) (hi : H.toSubgroup.index = 2) :
    ∃ χ : K →ₜ* ℂ, (∀ g ∈ H, χ g = 1) ∧ (∀ g, g ∉ H → χ g = -1) := by
  classical
  let f (g : K) : ℂ := if g ∈ H then 1 else -1
  have h : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    refine continuousAt_const (y := f x) |>.congr ?_
    by_cases hx : x ∈ H
    · filter_upwards [H.isOpen.mem_nhds hx] with y hy
      simp [f, hx, show y ∈ H from hy]
    · filter_upwards [H.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [f, hx, show y ∉ H from hy]
  have hmul : ∀ x y, f (x*y) = f x * f y := by
    intro x y
    have hxy : x*y ∈ H ↔ (x ∈ H ↔ y ∈ H) := Subgroup.mul_mem_iff_of_index_two hi
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;> simp [f, hxy, hx, hy]
  exact ⟨⟨⟨⟨f, by simp [f]⟩, hmul⟩, h⟩, fun _ hx => ite_eq_left hx, fun _ hx => ite_eq_right hx⟩

open _root_.ContinuousMonoidHom Langlands.ContinuousMonoidHom

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

local notation "b" => ClosureHom.id ℚ

/-- Compact restriction and enlargement. Q is the symmetrization of P.
T is twice Q on the mask and zero off. -/
private lemma compact_enlarge (Q : Param (ZF K b)) (ht : Q.TimeTrivial)
    (H : OpenSubgroup K) (hi : H.toSubgroup.index = 2) :
    ∃ (τ : URep K) (T : Param (ZF K b)),
      Q ≤ T ∧ (∀ z, T.char z = τ.char z.2.val) ∧
      (∀ z : ZF K b, z.2.val ∈ H → τ.char z.2.val = (Q+Q).char z) ∧
      (∀ g, g ∉ H → τ.char g = 0) ∧
      ( (∀ z, (Q.char z).im = 0) → ∀ g, (τ.char g).im = 0 ) := by
  let f : K →ₜ* KF K b :=
    (ContinuousMonoidHom.id K).codRestrict _ fun x =>
      (mem_KF ..).mpr ⟨_, ClosureHom.id_galMap_apply _⟩
  let j := (inr (Multiplicative ℝ) _).comp f
  let π : ZF K b →ₜ* K := (KF.subtype K b).comp (snd _ _)
  let R := Q.comp j
  have hR : R.comp π = Q := Param.ext (funext (fun z => (ht z.1 z.2).symm))
  obtain ⟨χ, hχ, hχ'⟩ := sign H hi
  let t := R + R * Param.line χ
  obtain ⟨x, hx⟩ := (Param.unitary_iff_exists t).mp t.unitary_of_compact
  let τ := x.urep
  have htτ : τ.char = t.char := by
    rw [← hx]
    exact τ.char_toParam.symm
  have hm (g) : τ.char g = Q.char (j g) + Q.char (j g) * χ g := by
    rw [htτ]
    simp [t, R]
  refine ⟨τ, t.comp π, ?_, fun z => ?_, fun z hz => ?_, fun g hg => ?_, fun he g => ?_⟩
  · rw [Param.comp_add, hR]
    exact le_self_add
  · rw [htτ]
    rfl
  · have e : Q.char (j z.2.val) = Q.char z := (ht z.1 z.2).symm
    rw [hm, e, hχ _ hz, mul_one, Param.char_add, Pi.add_apply]
  · rw [hm, hχ' _ hg, mul_neg_one, add_neg_cancel]
  · by_cases hg : g ∈ H
    · simp [hm, hχ _ hg, he]
    · simp [hm, hχ' _ hg]

variable [HasLoc K] [ArchAPI K]

private lemma spectral (R : Param (ZF K b)) (hr : R.LAlg) (hu : R.Unitary)
    (v : InfinitePlace ℚ) :
    ∃ (n : ℕ) (_ : n = R.dim) (m : Fin n → ℤ),
      ∀ z : ℂˣ, R.char (locInf K b v (LocalWeil.ofComplex _ z)) =
        ∑ k, ((z : ℂ) / conj (z : ℂ)) ^ m k := by
  let σ := archEmb v.Comp
  let χ := σ.comp (algebraMap ℚ _)
  have he : R.HasRadial 0 := hr.hasRadial (by simpa)
  obtain ⟨n, hn, m, hm⟩ := weights _ (hr χ)
    (fun a ha => by simpa using he χ a ha)
  rw [Param.card_archWeights] at hn
  rw [R.archWeights_comp v σ (isometry_archEmb _)] at hm
  refine ⟨n, hn, m, fun z => ?_⟩
  rw [← hm, ← Param.char_complexIn, Param.complexIn_archEmb]
  rfl

public lemma enlarge [Stabilizers K] [FullLocal K] [FullLocalBasic K]
    {v : InfinitePlace ℚ} (X : Prolong K b v) (hloc : locInf K b v = X.locInf)
    (H : OpenSubgroup K) (hi : H.toSubgroup.index = 2)
    (c : H →ₜ* ℂ) (hn : ∀ g, ‖c g‖ = 1)
    (hj : (X.locInf (LocalWeil.j _)).2.val ∉ H)
    (hm : ∀ z, (X.locInf (LocalWeil.ofComplex _ z)).2.val ∈ H)
    (hc : ∀ z, c ⟨_, hm z⟩ = (z : ℂ) / conj (z : ℂ))
    (P : Param (ZF K b)) (hp : 0 < P.dim) (hr : P.LAlg) (hu : P.Unitary)
    (ht : P.TimeTrivial) :
    ∃ (T : Param (ZF K b)) (τ : URep K) (n : ℕ) (m : Fin n → ℤ),
      P ≤ T ∧ (∀ z, T.char z = τ.char z.2.val) ∧
      Sung (H := H.toSubgroup) τ c m := by
  let Q := P + P.dual
  have hQr : Q.LAlg := hr.add hr.dual
  have hQu : Q.Unitary := hu.add hu.dual
  have hQt : Q.TimeTrivial := ht.add ht.dual
  have hQ (z) : (Q.char z).im = 0 := by simp [Q, hu.char_inv]
  obtain ⟨τ, T, hQT, hT, hτ, hτ0, hreal⟩ := compact_enlarge Q hQt H hi
  obtain ⟨n, hnd, m, hf⟩ := spectral (Q + Q) (hQr.add hQr) (hQu.add hQu) v
  rw [hloc] at hf
  have hd : 0 < n := by simp [hnd, Q, hp]
  refine ⟨T, τ, n, m, (show P ≤ Q from le_self_add).trans hQT, hT,
    ?_, hd, ?_, hreal hQ, hτ0 _⟩
  · apply Chime.of_arch hi X hj hm hn hc
    intro z
    rw [hτ _ (hm z), hf]
    rfl
  · have he := hτ 1 (H.one_mem)
    change τ.char 1 = _ at he
    rw [URep.char, map_one, Matrix.trace_one, Fintype.card_fin, Param.char_one_group, ← hnd] at he
    rwa [show τ.dim = n by exact_mod_cast he]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
