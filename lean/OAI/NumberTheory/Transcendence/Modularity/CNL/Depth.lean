module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.Improvement
public import OAI.NumberTheory.Transcendence.Modularity.CNL.Basic
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Integral constants in an asymptotic field

For a compact Hausdorff regular local ring `A`, quotient sequences by
"deep" sequences (order grows faster than any multiple of the scale `n i`,
along a fixed ultrafilter). In the surviving fraction field, `A` is
relatively integrally closed. Proof by finite modules, the improvement lemma,
and compactness; the improvement estimate scales *linearly* in the denominator
order, crucial here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

namespace Orders

open IsLocalRing Filter Function
open scoped Topology

structure Scale where
  n : ℕ → ℕ
  pos : ∀ i, 0 < n i
  u : Ultrafilter ℕ

namespace Scale

variable {A : Type*} [CommRing A] [IsRegularLocalRing A]

local notation "𝔪" => maximalIdeal A

/-- The ideal of deep sequences. -/
def deep (S : Scale) (A : Type*) [CommRing A] [IsRegularLocalRing A] : Ideal (ℕ → A) where
  carrier := {a | ∀ C : ℕ, ∀ᶠ i in S.u, a i ∈ maximalIdeal A ^ (C * S.n i)}
  zero_mem' _ := Eventually.of_forall (fun _ ↦ zero_mem _)
  add_mem' ha hb C := (ha C).mp ((hb C).mono fun _ hb ha ↦ add_mem ha hb)
  smul_mem' _ _ ha C := (ha C).mono fun _ ha ↦ Ideal.mul_mem_left _ _ ha

variable {S : Scale}

lemma const_eq_zero {a : A} (h : (fun _ ↦ a) ∈ S.deep A) : a = 0 := by
  by_contra hn
  obtain ⟨s, hs⟩ := exists_order hn
  obtain ⟨i, hi⟩ := (h (s+1)).exists
  exact hs.not_mem (Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right _ (S.pos i)) hi)

lemma shallow {a : ℕ → A} (ha : a ∉ S.deep A) :
    ∃ (s : ℕ → ℕ) (C : ℕ), ∀ᶠ i in S.u, HasOrder (a i) (s i) ∧ s i < C * S.n i := by
  obtain ⟨C, hC⟩ := not_forall.mp ha
  have h : ∀ᶠ i in S.u, a i ∉ 𝔪 ^ (C * S.n i) := Ultrafilter.compl_mem_iff_notMem.mpr hC
  choose! s hs hs' using fun i (hi : a i ∉ 𝔪 ^ (C * S.n i)) ↦ exists_order_lt hi
  exact ⟨s, C, h.mono fun i hi ↦ ⟨hs' i hi, hs i hi⟩⟩

instance : (S.deep A).IsPrime where
  ne_top' h := one_ne_zero (const_eq_zero (a := (1 : A)) (h.ge trivial))
  mem_or_mem' {a b} hab := by
    by_contra! h
    obtain ⟨s, C, hs⟩ := shallow h.1
    obtain ⟨t, D, ht⟩ := shallow h.2
    obtain ⟨i, hi, hs, ht⟩ := ((hab (C+D)).and (hs.and ht)).exists
    rw [add_mul] at hi
    exact (add_lt_add hs.2 ht.2).not_ge ((hs.1.mul ht.1).ge hi)

private lemma compact [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A]
    {b a : ℕ → A} {s : ℕ → ℕ}
    (hb : ∀ᶠ i in S.u, b i ∈ 𝔪 ^ s i)
    (h : ∀ k, ∀ᶠ i in S.u, ∃ z, a i - b i * z ∈ 𝔪 ^ (s i + k)) :
    ∃ x, ∀ k, ∀ᶠ i in S.u, a i - b i * x ∈ 𝔪 ^ (s i + k) := by
  by_contra! hn
  choose k hh using hn
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun x ↦ {z | z - x ∈ 𝔪 ^ k x}) (fun x _ ↦
      ((isOpen_maximalIdeal_pow A (k x)).preimage (continuous_id'.sub continuous_const)).mem_nhds
        (by simp))
  obtain ⟨i, hbi, hi, z, hz⟩ := (hb.and (((eventually_all_finite t.finite_toSet).mpr
    (fun x _ ↦ hh x)).and (h (t.sup k)))).exists
  obtain ⟨x, hx, hxz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
  apply hi x hx
  rw [show a i - b i * x = a i - b i * z + b i * (z-x) by ring]
  exact add_mem (Ideal.pow_le_pow_right (by gcongr; exact Finset.le_sup hx) hz)
    (mul_pow_mem hbi hxz)

/-! ### Lift an integral algebra after clearing denominators -/

variable {E : Type*} [Field E]

private lemma clear (R : Subring E)
    (g : Finset E) (h : ∀ x ∈ g, x ∈ Subfield.closure (R : Set E)) :
    ∃ b ∈ R, b ≠ 0 ∧ ∀ x ∈ g, b * x ∈ R := by
  classical
  induction g using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | @insert x g _ ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    obtain ⟨b, hb, hb0, hbg⟩ := ih h.2
    obtain ⟨c, hc, d, hd, rfl⟩ := (show ∃ c ∈ R, ∃ d ∈ R, c / d = x by
      simpa using Subfield.mem_closure_iff.mp h.1)
    by_cases hd0 : d = 0
    · exact ⟨b, hb, hb0, by simp [hd0], hbg⟩
    refine ⟨d * b, mul_mem hd hb, mul_ne_zero hd0 hb0, ?_, fun y hy ↦ ?_⟩
    · rw [mul_comm d, mul_assoc, mul_div_cancel₀ _ hd0]
      exact mul_mem hb hc
    · rw [mul_assoc]; exact mul_mem hd (hbg y hy)

variable [Algebra A E]

omit [IsRegularLocalRing A] in
private lemma lift (φ : (ℕ → A) →ₐ[A] E) (B : Subalgebra A E)
    (hB : B.toSubmodule.FG) (hc : ∀ x ∈ B, x ∈ Subfield.closure (Set.range φ)) :
    ∃ (V : Submodule A (ℕ → A)) (b : ℕ → A), V.FG ∧ b ∈ V ∧ φ b ≠ 0 ∧
      V.map φ.toLinearMap = B.toSubmodule.map (LinearMap.mulLeft A (φ b)) := by
  obtain ⟨g, hg⟩ := hB
  obtain ⟨d, -, hd, hdg⟩ := clear φ.range.toSubring g (fun x hx ↦
    hc x (hg.le (Submodule.subset_span hx)))
  choose a ha using fun x : g ↦ (show ∃ a, φ a = d * x from hdg x x.2)
  let V := Submodule.span A (Set.range a)
  have he : V.map φ.toLinearMap = B.toSubmodule.map (LinearMap.mulLeft A d) := by
    rw [← hg, Submodule.map_span, Submodule.map_span, ← Set.range_comp]
    have h : (g : Set E) = Set.range (Subtype.val : g → E) := (Subtype.range_val ..).symm
    conv_rhs => rw [h, ← Set.range_comp]
    exact congrArg (fun f ↦ Submodule.span A (Set.range f)) (funext ha)
  have hd' : d ∈ V.map φ.toLinearMap := he.ge ⟨1, B.one_mem, mul_one d⟩
  obtain ⟨b, hb, e⟩ := hd'
  change φ b = d at e
  exact ⟨V, b, Submodule.fg_span (Set.finite_range _), hb, e.symm ▸ hd, e.symm ▸ he⟩

section

variable {φ : (ℕ → A) →ₐ[A] E} {B : Subalgebra A E}
  {V : Submodule A (ℕ → A)} {b : ℕ → A}
  (he : V.map φ.toLinearMap = B.toSubmodule.map (LinearMap.mulLeft A (φ b)))
include he

omit [IsRegularLocalRing A] in
private lemma rep (x : E) (hx : x ∈ B) : ∃ a ∈ V, φ a = φ b * x :=
  he.ge ⟨x, hx, rfl⟩

omit [IsRegularLocalRing A] in
private lemma pair {a} (ha : a ∈ V * V) : ∃ c ∈ V, φ (b * c) = φ a := by
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro a ha a' ha'
    obtain ⟨x, hx, ex⟩ := he.le ⟨_, ha, rfl⟩
    obtain ⟨y, hy, ey⟩ := he.le ⟨_, ha', rfl⟩
    change φ b * x = φ a at ex
    change φ b * y = φ a' at ey
    obtain ⟨c, hc, ec⟩ := rep he _ (B.mul_mem hx hy)
    refine ⟨c, hc, ?_⟩
    rw [map_mul, ec, map_mul, ← ex, ← ey]
    ring
  · rintro a a' ⟨c, hc, ec⟩ ⟨c', hc', ec'⟩
    exact ⟨_, add_mem hc hc', by rw [mul_add, map_add, map_add, ec, ec']⟩

variable (hφ : RingHom.ker φ = S.deep A) (hV : V.FG)
include hφ hV

private lemma component (D : ℕ) :
    ∀ᶠ i in S.u, let J := V.map (Pi.evalAlgHom A _ i).toLinearMap
      J * J ≤ Ideal.span {b i} * J ⊔ 𝔪 ^ (D * S.n i) := by
  simp only [← Submodule.map_mul, Submodule.map_le_iff_le_comap]
  obtain ⟨g, hg⟩ := hV.mul hV
  simp only [← hg, Submodule.span_le, Set.subset_def]
  apply (eventually_all_finite g.finite_toSet).mpr
  intro a ha
  obtain ⟨c, hc, ec⟩ := pair he (hg.le (Submodule.subset_span ha))
  have hd : a - b * c ∈ S.deep A := hφ.le (by simp [ec])
  filter_upwards [hd D] with i hi
  exact Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_singleton_mul.mpr ⟨_, ⟨c, hc, rfl⟩, rfl⟩,
    _, hi, add_sub_cancel ..⟩

variable {s : ℕ → ℕ} {C : ℕ} (hb : b ∈ V)
  (hs : ∀ᶠ i in S.u, HasOrder (b i) (s i) ∧ s i < C * S.n i)
include hb hs

private lemma approx (k : ℕ) :
    ∀ᶠ i in S.u, Approx (V.map (Pi.evalAlgHom A _ i).toLinearMap) (b i) (s i) (k * (s i+1)) := by
  filter_upwards [component he hφ hV (C+C+k*C), hs] with i hi h
  refine ⟨h.1, ⟨_, hb, rfl⟩, hi.trans (sup_le_sup_left (Ideal.pow_le_pow_right ?_) _)⟩
  rw [add_mul, add_mul, mul_assoc]
  exact add_le_add (add_le_add h.2.le h.2.le) (Nat.mul_le_mul_left k h.2)

private lemma vanish {a : ℕ → A} (x : B) (ha : φ a = φ b * x)
    (hd : ∀ k, ∀ᶠ i in S.u, a i ∈ 𝔪 ^ (s i + k)) [Module.Finite A B] :
    x = 0 := by
  rw [← Ideal.span_singleton_eq_bot]
  apply Ideal.eq_bot_of_under_eq_bot (R := A)
  refine bot_unique fun r hr ↦ ?_
  obtain ⟨y, e⟩ := Ideal.mem_span_singleton.mp hr
  have e' : algebraMap A E r = x.val * y.val := congrArg Subtype.val e
  obtain ⟨c, hc, ec⟩ := rep he y y.2
  have d : b*b*algebraMap A (ℕ → A) r - c*a ∈ S.deep A := by
    apply hφ.le
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul, map_mul, φ.commutes, e', ec, ha]
    ring
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing 𝔪 Ideal.IsPrime.ne_top']
  refine Ideal.mem_iInf.mpr fun k ↦ ?_
  obtain ⟨i, hi, hxi, hai, hei⟩ := (hs.and
    ((approx he hφ hV hb hs k).and ((hd k).and (d (C+C+k))))).exists
  have hci := hxi.base ⟨c, hc, rfl⟩
  apply (hi.1.mul hi.1).cancel
  rw [← sub_add_cancel (b i * b i * r) (c i * a i)]
  apply add_mem
  · refine Ideal.pow_le_pow_right ?_ hei
    rw [add_mul, add_mul]
    exact add_le_add (add_le_add hi.2.le hi.2.le) (Nat.le_mul_of_pos_right _ (S.pos i))
  · rw [add_assoc]; exact mul_pow_mem hci hai

end

/-- Integral elements in the fraction field are constant. -/
theorem integral [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A]
    {φ : (ℕ → A) →ₐ[A] E} (hφ : RingHom.ker φ = S.deep A)
    {y : E} (hy : y ∈ Subfield.closure (Set.range φ)) (hi : IsIntegral A y) :
    ∃ r, algebraMap A E r = y := by
  let B := Algebra.adjoin A ({y} : Set E)
  have hyB : y ∈ B := Algebra.subset_adjoin rfl
  have hf := Algebra.finite_adjoin_simple_of_isIntegral hi
  obtain ⟨V, b, hV, hb, hb0, he⟩ := lift φ B (Module.Finite.iff_fg.mp hf)
    (fun _ hy' ↦ Algebra.adjoin_induction (by simpa)
      (fun r ↦ Subfield.subset_closure ⟨_, φ.commutes r⟩)
      (fun _ _ _ _ ↦ add_mem) (fun _ _ _ _ ↦ mul_mem) hy')
  obtain ⟨s, C, hs⟩ := shallow (show b ∉ S.deep A from fun h ↦ hb0 (hφ.ge h))
  obtain ⟨a, ha, ea⟩ := rep he y hyB
  obtain ⟨r, hr⟩ := compact (a := a) (hs.mono fun _ hi ↦ hi.1.mem)
    (fun k ↦ (approx he hφ hV hb hs k).mono fun _ h ↦ h.improve ⟨_, ha, rfl⟩ le_rfl)
  have eq : y - algebraMap A E r = 0 := congrArg Subtype.val
    (vanish he hφ hV hb hs (a := a - b * algebraMap _ _ r)
      ⟨_, B.sub_mem hyB (B.algebraMap_mem r)⟩ (by rw [map_sub, map_mul, ea, φ.commutes, ← mul_sub]) hr)
  exact ⟨r, (sub_eq_zero.mp eq).symm⟩

end Scale

end Orders

end OAI.NumberTheory.Transcendence.Modularity.CNL
