module

public import OAI.NumberTheory.Langlands.AG.Op.Ticket
public import OAI.NumberTheory.Langlands.AG.Op.ProjLaw

import Mathlib.LinearAlgebra.Lagrange

/-!
# Reciprocal Euler factors for a rectangular tower

If bundles are chosen as successive quotient lines and we exhibit a grid
of sections with distinct weights (within each choice), orientation has
the point expansion with coefficients reciprocal Euler products.

For use in the same-factor exchange calculation in two directions at
once. Uses only the ordinary normalization (`ProjLaw`) and weights of
the two distinguished lines along the given sections. In particular, no
compatibility of sections at the first choice is required of the input.
-/

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio

open Finset Polynomial

variable {K : Type*} [Field K] {A : Type} [DecidableEq A]

@[expose] public def diffs (w : A → K) (s : Finset A) (i : A) : K :=
  ∏ j ∈ s.erase i, (w i - w j)

public lemma diffs_ne {w : A → K} (hw : Function.Injective w) (s : Finset A) (i : A) :
    diffs w s i ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ h => sub_ne_zero.mpr (hw.ne (mem_erase.mp h).1.symm)

lemma sum_over_diffs {w : A → K} (hw : Function.Injective w) {s : Finset A} {m r : ℕ}
    (hr : s.card = r) (hm : m < r) :
    ∑ i : s, (diffs w s i)⁻¹ * w i ^ m = if m + 1 = r then 1 else 0 := by
  subst r
  have h := Lagrange.coeff_eq_sum (s := s) hw.injOn (P := X ^ m)
    (by rw [degree_X_pow]; exact_mod_cast hm)
  rw [coeff_X_pow] at h
  simp only [eval_pow, eval_X, div_eq_inv_mul] at h
  refine Eq.trans (s.sum_attach (fun i => (diffs w s i)⁻¹ * w i ^ m)) ?_
  refine h.symm.trans ?_
  split_ifs <;> first | rfl | omega


lemma grid_moment {w : A → K} (hw : Function.Injective w) {s : Finset A}
    {t : s → Finset A} {r u : ℕ} (hs : s.card = r) (ht : ∀ a, (t a).card = u)
    {i j : ℕ} (hi : i < r) (hj : j < u) :
    ∑ ab : (a : s) × ↥(t a), (diffs w s ab.1 * diffs w (t ab.1) ab.2)⁻¹ *
      w ab.2 ^ j * w ab.1 ^ i = if i + 1 = r ∧ j + 1 = u then 1 else 0 := by
  rw [Fintype.sum_sigma]
  simp_rw [mul_inv, mul_assoc, ← mul_assoc _ (_ ^ j), ← mul_sum,
    ← sum_mul, sum_over_diffs hw (ht _) hj]
  split
  next e => simpa [e] using sum_over_diffs hw hs hi
  · simp [*]

end OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio

namespace OAI.NumberTheory.Langlands.AG.Op

open Space
variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
  {K : Type*} [Field K]
  {X Y Z T : Space k} {φ : A T →+* K}
  {I : Type} [Fintype I]

lemma Expansion.of_value {a : A T} {c : I → K} {s : I → (T ⟶ T)}
    {e : ∀ i, s i ≫ 𝟙 T = 𝟙 T} (h : φ a = ∑ i, c i) :
    Expansion φ a s e c := by
  intro l hl
  rw [show l a = φ a * l 1 by simpa [scale_coh] using hl a 1, h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have p : point (s i) (e i) = 1 :=
    (point_congr ((Category.comp_id _).symm.trans (e i))).trans (point_id T)
  rw [p]

section
variable {g : Y ⟶ X} {f : X ⟶ T} {h : Y ⟶ T} {ξ : A Y} {o : Op g} {r : ℕ}

/-- A φ-linear form on bundle operations factors as a sum of such forms
on individual moments. -/
lemma ProjLaw.forms (H : ProjLaw o ξ r) (rf : BRep f) (d : g ≫ f = h) (l : Op h →+ K)
    (hl : ∀ a β, l (scale a β) = φ a * l β) :
    ∃ m : ℕ → Op f →+ K, (∀ i a β, m i (scale a β) = φ a * m i β) ∧
      ∀ β, l β = ∑ i ∈ Finset.range r, m i (bundleGet ξ d i β) := by
  have t := H.ops rf d
  have scale_get (a : A T) (i) (β) :
      scale a (bundleGet ξ d i β) = bundleGet ξ d i (scale a β) := by
    change scale _ ((β.thenAs _ _).post _ _) = _
    rw [scale_post H.proper rf, scale_thenAs (.id _) (d ▸ H.proper.rep.comp rf)]
    rfl
  choose b hb using show ∀ (j : ℕ) (β : Op f), ∃ γ, ∀ i < r,
      bundleGet ξ d i γ = if i = j then β else 0 by
    intro j β
    obtain ⟨_, w⟩ := t.toTriangular.moments_surj le_rfl (fun i => if i = j then β else 0)
      (by omega)
    exact ⟨_, w⟩
  have add (j) (β β') : b j (β + β') = b j β + b j β' := t.detect fun i hi => by
    rw [map_add, hb _ _ i hi, hb _ _ i hi, hb _ _ i hi]
    split
    · rfl
    · exact (zero_add _).symm
  refine ⟨fun j => l.comp (AddMonoidHom.mk' (b j) (add j)), ?_, ?_⟩
  · intro j a β
    change l (b j _) = φ a * l (b j _)
    rw [← hl]
    exact congrArg l (t.detect fun i hi => by rw [hb _ _ i hi, ← scale_get, hb _ _ i hi,
      apply_ite (scale a), map_zero])
  · intro β
    change _ = ∑ j ∈ _, l (b j _)
    rw [← map_sum]
    exact congrArg l (t.detect fun i hi => by
      simp only [map_sum, fun j β => hb j β i hi, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_range.mpr hi)])

lemma ProjLaw.of_moments [ProperCancel (Space k)] (H : ProjLaw o ξ r) (rf : BRep f)
    (d : g ≫ f = h)
    {β : Op h} {s : I → (T ⟶ Y)} {e : ∀ i, s i ≫ h = 𝟙 T} {c : I → K}
    (hc : ∀ m < r, Expansion φ (bundleGet ξ d m β)
      (fun i => s i ≫ g) (fun i => by rw [Category.assoc, d, e])
      (fun i => c i * φ (A.pull (s i) ξ) ^ m)) :
    Expansion φ β s e c := by
  intro l hl
  obtain ⟨n, hn, eq⟩ := H.forms rf d l hl
  simp_rw [eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => (hc m (Finset.mem_range.mp hm) (n m)
    (hn m)).trans (Finset.sum_congr rfl fun i _ => ?_)
  change _ = c i * n m (((point _ _).thenAs _ _).post _ _)
  rw [point_scale (d ▸ H.proper.rep.comp rf), ← scale_post H.proper rf, hn, map_pow,
    map_pow, ← mul_assoc]
  congr 2
  exact (point_post H.proper rf ..).symm

lemma ProjLaw.get_then (H : ProjLaw o ξ r) (rf : BRep f) (d : g ≫ f = h)
    (α : Op f) {m : ℕ} (hm : m < r) :
    bundleGet ξ d m (α.thenAs o d) = if m + 1 = r then α else 0 := by
  convert (H.ops rf d).pair (j := 0) hm α using 2
  change _ = (α.thenAs o d).thenAs (ξ ^ 0) _
  rw [pow_zero, A.one_def, thenAs_unit _ (d ▸ H.proper.rep.comp rf)]

end

open LatticeModifications.Fix.Ratio
variable [ProperCancel (Space k)]

public theorem Ticket.rectangle {f : Y ⟶ X} {g : Z ⟶ Y} {α : Op f} {β : Op g}
    {ξ : A Y} {η : A Z} {r u : ℕ}
    (H : ProjLaw α ξ r) (H' : ProjLaw β η u)
    {J : Type} [DecidableEq J] {s : Finset J} {t : s → Finset J}
    (hs : s.card = r) (ht : ∀ a, (t a).card = u)
    {w : J → K} (hw : Function.Injective w) {x : T ⟶ X}
    {z : ((a : s) × ↥(t a)) → (T ⟶ Z)}
    (hz : ∀ i, z i ≫ g ≫ f = x)
    (hz₁ : ∀ i, φ (A.pull (z i ≫ g) ξ) = w i.1)
    (hz₂ : ∀ i, φ (A.pull (z i) η) = w i.2) :
    Ticket φ (α.thenOp β) x z
      (fun i => (diffs w s i.1 * diffs w (t i.1) i.2)⁻¹) := by
  obtain ⟨_, v, p, P⟩ := obtain_pb f x
  obtain ⟨_, a, q, Q⟩ := obtain_pb g v
  choose c eq e using fun i => (Q.paste_vert P).exists_lift (z i) (𝟙 T)
    (by rw [hz, Category.id_comp])
  refine ⟨H'.proper.rep.comp H.proper.rep, _, _, _, Q.paste_vert P, c, e, eq, ?_⟩
  rw [thenOp, thenAs_base _ _ H.proper.rep H'.proper.rep P Q rfl]
  have H₁ := H.base P
  have H₂ := H'.base Q
  apply H₂.of_moments H₁.proper.rep rfl
  intro j hj
  apply H₁.of_moments (.id _) (Category.comp_id _)
  intro i hi
  apply Expansion.of_value
  simp_rw [← A.pull_comp, eq, Category.assoc, ← Q.w, ← Category.assoc, eq, hz₁, hz₂]
  rw [grid_moment hw hs ht hi hj, H₂.get_then H₁.proper.rep _ _ hj]
  have e₁ := H₁.get_then (.id _) (Category.comp_id _) 1 hi
  rw [A.one_def, unit_thenAs _ H₁.proper.rep, ← A.one_def] at e₁
  split
  next e => rw [e₁, apply_ite φ, map_one, map_zero]; simp [e]
  next e => simp [e]

end OAI.NumberTheory.Langlands.AG.Op
