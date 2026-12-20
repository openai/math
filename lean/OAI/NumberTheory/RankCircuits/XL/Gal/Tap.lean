module

public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import Mathlib.Algebra.Module.ZMod
public import OAI.NumberTheory.RankCircuits.XL.Gal.Metal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p : Nat.Primes} {ι : Type*}

/-- Common residue in the prime field, across the sample. -/
def Dry (R : Subalgebra ℤ_[p] (ι → QL p)) : Prop :=
  ∀ x ∈ R, ∃ a, ∀ i, Reduces (x i) a

/-- A (continuous) derivation at the residue map, extended for convenience to
a function on the ambient ring. -/
structure Tap (R : Subalgebra ℤ_[p] (ι → QL p)) where
  dry : Dry R
  d : (ι → QL p) → ZMod p
  continuous : ContinuousOn d R
  ink (u : ℤ_[p]) : d (algebraMap _ _ u) = 0
  add {x y} (hx : x ∈ R) (hy : y ∈ R) : d (x + y) = d x + d y
  mul {x y} (hx : x ∈ R) (hy : y ∈ R)
      {a b} (ex : ∀ i, Reduces (x i) a) (ey : ∀ i, Reduces (y i) b) :
    d (x * y) = d x * b + a * d y

open IsUltrametricDist Filter Topology

namespace Tap

/-! ## Separation

If the testing ring S does not contain R, choose a point at maximum distance
δ from S ∩ R. Products in R of two elements of norm <1 actually lie at
distance <δ from S ∩ R. Detect this last layer by a linear functional.
-/

lemma nonzero_additive {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    {x : M} (hx : x ≠ 0) : ∃ f : M →+ ZMod p, f x ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) hx
  exact ⟨f.toAddMonoidHom, hf⟩

lemma detect {M : Type*} [AddCommGroup M] (N : AddSubgroup M)
    (hp : ∀ x, (p : ℕ) • x ∈ N) {x : M} (hx : x ∉ N) :
    ∃ f : M →+ ZMod p, f x ≠ 0 ∧ ∀ y ∈ N, f y = 0 := by
  let q := QuotientAddGroup.mk' N
  have ker (y) : q y = 0 ↔ y ∈ N := QuotientAddGroup.eq_zero_iff _
  let inst := QuotientAddGroup.zmodModule hp
  obtain ⟨f, hf⟩ := nonzero_additive (p := p) ((ker x).not.mpr hx)
  exact ⟨f.comp q, hf, fun y hy =>
    show f (q y) = 0 by rw [(ker y).mpr hy, map_zero]⟩

section

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [CompactSpace A]

private lemma peak (hp : ‖((p : ℕ) : A)‖ < 1)
    (dry : ∀ x : A, ∃ a : ℕ, ‖x - a‖ < 1)
    (B : Subring A) (hb : IsCompact (B : Set A)) (hn : ∃ x, x ∉ B) :
    ∃ f : A →+ ZMod p,
      Continuous f ∧ (∃ x, f x ≠ 0) ∧ (∀ x ∈ B, f x = 0) ∧
      ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → f (x * y) = 0 := by
  have ne : (B : Set A).Nonempty := ⟨0, B.zero_mem⟩

  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (Metric.continuous_infDist_pt (B : Set A)).continuousOn
  let d := Metric.infDist t (B : Set A)
  have top (b : A) (hm : b ∈ B) : d ≤ ‖t - b‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hm
  have approx (x : A) : ∃ b ∈ B, ‖x - b‖ ≤ d := by
    obtain ⟨b, hm, e⟩ := hb.exists_infDist_eq_dist ne x
    exact ⟨b, hm, by rw [← dist_eq_norm, ← e]; exact ht (Set.mem_univ _)⟩
  have hd : 0 < d := by
    obtain ⟨x, hx⟩ := hn
    obtain ⟨b, hm, e⟩ := approx x
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hm hx).symm)).trans_le e
  have lt : d < 1 := by
    obtain ⟨a, ha⟩ := dry t
    exact (top _ (natCast_mem B a)).trans_lt ha

  let N : AddSubgroup A :=
    { carrier := {x | ∃ b ∈ B, ‖x - b‖ < d}
      zero_mem' := ⟨0, B.zero_mem, by simpa⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
        refine ⟨_, B.add_mem ha hb, ?_⟩
        rw [add_sub_add_comm]
        exact (norm_add_le_max ..).trans_lt (max_lt ea eb)
      neg_mem' := by
        rintro _ ⟨a, ha, ea⟩
        exact ⟨_, B.neg_mem ha, by rw [neg_sub_neg, norm_sub_rev]; exact ea⟩ }
  have hout : t ∉ N := by rintro ⟨b, hm, e⟩; exact e.not_ge (top b hm)
  have shrink {x y : A} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ d) : ‖x*y‖ < d :=
    (norm_mul_le ..).trans_lt ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hd hx))
  have pn (x : A) : (p : ℕ) • x ∈ N := by
    obtain ⟨b, hm, e⟩ := approx x
    refine ⟨_, B.mul_mem (natCast_mem B (p : ℕ)) hm, ?_⟩
    rw [nsmul_eq_mul, ← mul_sub]
    exact shrink hp e
  obtain ⟨f, hf, hN⟩ := detect N pn hout
  refine ⟨f, ?_, ⟨t,hf⟩, fun x h => hN x ⟨x,h,by simpa⟩, fun x y hx hy => hN _ ?_⟩
  · refine ((IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_).continuous
    filter_upwards [Metric.ball_mem_nhds x hd] with y e
    rw [← sub_eq_zero, ← map_sub]
    exact hN _ ⟨0, B.zero_mem, by rwa [sub_zero, ← dist_eq_norm]⟩
  · obtain ⟨a, ha, ea⟩ := approx x
    obtain ⟨b, hb, eb⟩ := approx y
    have hla : ‖a‖ < 1 := by
      rw [← sub_sub_self x a]
      rw [sub_eq_add_neg]
      exact (norm_add_le_max ..).trans_lt (max_lt hx (by rw [norm_neg]; exact ea.trans_lt lt))
    refine ⟨_, B.mul_mem ha hb, ?_⟩
    rw [show x*y - a*b = y*(x-a) + a*(y-b) by ring]
    exact (norm_add_le_max ..).trans_lt (max_lt (shrink hy ea) (shrink hla eb))

end

variable {R : Subalgebra ℤ_[p] (ι → QL p)}

private lemma sub_close [Fintype ι] (x : R) (a : ZMod p)
    (h : ∀ i, Reduces (x.val i) a) : ‖x - (a.val : R)‖ < 1 := by
  change ‖R.val (x - (a.val : R))‖ < 1
  rw [map_sub, map_natCast]
  exact (pi_norm_lt_iff one_pos).mpr h

/-- Cotangent criterion. -/
theorem separation [Finite ι] (hR : R.toSubmodule.FG) (hd : Dry R)
    (S : Subalgebra ℤ_[p] (ι → QL p)) (hn : ¬ R ≤ S) :
    ∃ T : Tap R, (∃ x ∈ R, T.d x ≠ 0) ∧ (∀ x ∈ R, x ∈ S → T.d x = 0) := by
  classical
  cases nonempty_fintype ι
  let B := S.comap R.val
  have : Module.Finite ℤ_[p] R := Module.Finite.iff_fg.mpr hR
  have : CompactSpace R := isCompact_iff_compactSpace.mp (sample_compact hR)
  have hb : IsCompact (B : Set R) :=
    Submodule.isCompact_of_fg (IsNoetherian.noetherian B.toSubmodule)
  have hn' : ∃ x : R, x ∉ B := by
    by_contra! h
    exact hn (fun x hx => h ⟨x,hx⟩)
  have hp : ‖((p : ℕ) : R)‖ < 1 := by
    change ‖R.val ((p : ℕ) : R)‖ < 1
    rw [map_natCast]
    exact (pi_norm_lt_iff one_pos).mpr fun _ => North.norm_p_lt_one _

  have dry (x : R) : ∃ a : ℕ, ‖x - a‖ < 1 := by
    obtain ⟨a, ha⟩ := hd x x.property
    exact ⟨a.val, sub_close x a ha⟩
  obtain ⟨f, hc, ⟨t, ht⟩, hf, hxy⟩ := peak hp dry B.toSubring hb hn'
  let d x := if h : x ∈ R then f ⟨x,h⟩ else 0
  have eq (x) (hx : x ∈ R) : d x = f ⟨x,hx⟩ := dite_eq_left hx
  have zero (x) (hx : x ∈ R) (hs : x ∈ S) : d x = 0 := (eq ..).trans (hf ⟨x,hx⟩ hs)
  have leib (x y : R) (a b : ZMod p) (ha : ∀ i, Reduces (x.val i) a)
      (hb : ∀ i, Reduces (y.val i) b) :
      f (x*y) = f x * b + a * f y := by
    have h := hxy _ _ (sub_close x a ha) (sub_close y b hb)
    have hz := hf ((a.val : R)*(b.val : R)) (mul_mem (natCast_mem _ _) (natCast_mem _ _))
    rw [sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, hz, mul_comm x (b.val : R),
        ← nsmul_eq_mul, ← nsmul_eq_mul a.val, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_zero, mul_comm b,
        sub_sub, sub_eq_zero] at h
    exact h
  refine ⟨⟨hd, d, ?_, ?_, ?_, ?_⟩, ⟨t,t.property,(eq _ t.property).trans_ne ht⟩, zero⟩
  · exact continuousOn_iff_continuous_domRestrict.mpr (hc.congr fun x => (eq _ x.property).symm)
  · exact fun u => zero _ (R.algebraMap_mem _) (S.algebraMap_mem _)
  · intro x y hx hy
    rw [eq _ (R.add_mem hx hy), eq _ hx, eq _ hy]
    exact map_add f ⟨x,hx⟩ ⟨y,hy⟩
  · intro x y hx hy a b ha hb
    rw [eq _ (R.mul_mem hx hy), eq _ hx, eq _ hy]
    exact leib ⟨x,hx⟩ ⟨y,hy⟩ a b ha hb

variable (T : Tap R)

lemma d_zero : T.d 0 = 0 := by simpa using T.ink 0

lemma neg {x} (hx : x ∈ R) : T.d (-x) = -T.d x := by
  have h := T.add (R.neg_mem hx) hx
  rw [neg_add_cancel, d_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Kernel subalgebra in the ambient product. -/
def ker : Subalgebra ℤ_[p] (ι → QL p) where
  carrier := {x | x ∈ R ∧ T.d x = 0}
  algebraMap_mem' u := ⟨R.algebraMap_mem u, T.ink _⟩
  add_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨R.add_mem hx hy, by rw [T.add hx hy, ex, ey, add_zero]⟩
  mul_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    obtain ⟨a,ha⟩ := T.dry x hx
    obtain ⟨b,hb⟩ := T.dry y hy
    exact ⟨R.mul_mem hx hy, by rw [T.mul hx hy ha hb, ex, ey, zero_mul, mul_zero, add_zero]⟩

lemma mem_ker {x} : x ∈ T.ker ↔ x ∈ R ∧ T.d x = 0 := Iff.rfl

lemma ker_le : T.ker ≤ R := fun _ hx => hx.1

end Tap

end OAI.NumberTheory.RankCircuits.XL.Gal
