module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Good cuts on a Riemann–Zariski space

An elementary algebraic formalism used later for a binary Mayer–Vietoris argument.
Imagine cutting the relative space into the regions `|x| ≤ 1` and `|x| ≥ 1`,
then cutting again, etc., for a class of permitted tests. We ask:

* `detect`: the tests suffice (for a ring containing the base, the valuation-ring
  condition need only be checked on the tests);
* `normal`: for these cuts we have the naive description of everywhere-regular
  elements—one simply adjoins the elements defining the region to the normalized base.

We'll need this only in very particular situations. Here we develop the criterion
(including the elementary Laurent splitting that follows), localization tools, the case of the rational line, and
the case of algebraic extensions with a valuation base. The latter comes down to
a classical fact: the integral closure in the extension is a Prüfer domain.
-/

@[expose] public section
noncomputable section

open Set

namespace OAI.NumberTheory.Transcendence.RZ

variable {K : Type*} [Field K] {x y z : K} {A S : Set K}

/-- A set of elements generating a subring integrally closed in the ambient field. -/
def NormalSet (A : Set K) : Prop := regular (over A) ≤ Subring.closure A

lemma NormalSet.regular_eq (h : NormalSet A) :
    regular (over A) = Subring.closure A :=
  le_antisymm h (Subring.closure_le.mpr (subset_regular_over _))

/-- `A` base (already normalized), `S` tests. -/
structure GoodCuts (A S : Set K) : Prop where
  inv {x : K} : x ∈ S → x⁻¹ ∈ S
  detect : ∀ B : Subring K, A ⊆ B → (∀ x ∈ S, x ∈ B ∨ x⁻¹ ∈ B) → ∀ x, x ∈ B ∨ x⁻¹ ∈ B
  normal : ∀ ⦃D⦄, D ⊆ S → NormalSet (A ∪ D)

namespace GoodCuts

lemma add (h : GoodCuts A S) {D} (hD : D ⊆ S) : GoodCuts (A ∪ D) S where
  inv := h.inv
  detect B hB := h.detect B (subset_union_left.trans hB)
  normal := by
    intro E hE
    rw [union_assoc]
    exact h.normal (union_subset hD hE)

lemma cut (h : GoodCuts A S) (hx : x ∈ S) : GoodCuts (insert x A) S := by
  simpa using h.add (singleton_subset_iff.mpr hx)

lemma base (h : GoodCuts A S) : NormalSet A := by simpa using h.normal (empty_subset _)

end GoodCuts

lemma laurent_split (hx : x ≠ 0) (hz : z ∈ Subring.closure (insert x⁻¹ (insert x A))) :
    ∃ a ∈ Subring.closure (insert x A), ∃ b ∈ Subring.closure (insert x⁻¹ A), a + b = z := by
  let R := Subring.closure (insert x A)
  let T := Subring.closure (insert x⁻¹ A)
  rw [Subring.mem_closure_iff] at hz
  refine (AddSubgroup.mem_sup (s := R.toAddSubgroup) (t := T.toAddSubgroup)).mp
    ((AddSubgroup.closure_le _).mpr ?_ hz)
  intro y hy
  obtain ⟨n, a, ha, rfl⟩ : ∃ n : ℤ, ∃ a ∈ Subring.closure A, a * x ^ n = y := by
    induction hy using Submonoid.closure_induction with
    | one => exact ⟨0, 1, one_mem _, by simp⟩
    | mem y h =>
      rcases h with (rfl | rfl | h)
      · exact ⟨-1, 1, one_mem _, by simp⟩
      · exact ⟨1, 1, one_mem _, by simp⟩
      · exact ⟨0, _, Subring.subset_closure h, by simp⟩
    | mul y z _ _ i j =>
      obtain ⟨n, a, ha, rfl⟩ := i
      obtain ⟨m, b, hb, rfl⟩ := j
      exact ⟨n + m, a * b, mul_mem ha hb, by rw [zpow_add₀ hx]; ring⟩
  apply AddSubgroup.mem_sup.mpr
  cases n with
  | ofNat n =>
    exact ⟨_, R.mul_mem (Subring.closure_mono (subset_insert _ _) ha)
      (R.pow_mem (Subring.subset_closure (mem_insert _ _)) n), 0, zero_mem _, by simp⟩
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact ⟨0, zero_mem _, _, T.mul_mem (Subring.closure_mono (subset_insert _ _) ha)
      (T.pow_mem (Subring.subset_closure (mem_insert _ _)) (n+1)), zero_add _⟩

lemma GoodCuts.split (h : GoodCuts A S) (hx : x ∈ S)
    (hz : z ∈ regular (over (insert x⁻¹ (insert x A)))) :
    ∃ a ∈ regular (over (insert x A)), ∃ b ∈ regular (over (insert x⁻¹ A)), a + b = z := by
  obtain rfl | hn := eq_or_ne x 0
  · exact ⟨z, by simpa using hz, 0, zero_mem _, add_zero z⟩
  rw [(h.cut hx).base.regular_eq, (h.cut (h.inv hx)).base.regular_eq]
  exact laurent_split hn (((h.cut hx).cut (h.inv hx)).base hz)

/-! ## Compactness and localization of regular elements -/

open TopologicalSpace Spectral

lemma exists_regular_finite {D : Set K} (hz : z ∈ regular (over (A ∪ D))) :
    ∃ E : Set K, E.Finite ∧ E ⊆ D ∧ z ∈ regular (over (A ∪ E)) := by
  have hc := (isPatchClosed_over A).inter
    (isPatchClosed_of_isClosed (isOpen_basic z).isClosed_compl)
  obtain ⟨t, ht⟩ := @IsCompact.elim_finite_subfamily_closed (RZ K)
    (constructibleTopology _) _ D hc.isCompact_patch (fun x => basic x)
    (fun x => isPatchClosed_basic x.1) (by
      apply Set.disjoint_left.mpr
      rintro v ⟨ha, hn⟩ hd
      exact hn (hz v (union_subset ha (fun x hx => mem_iInter.mp hd ⟨x,hx⟩))))
  refine ⟨Subtype.val '' (t : Set D), t.finite_toSet.image _, by rintro _ ⟨x, -, rfl⟩; exact x.2, ?_⟩
  intro v hv
  by_contra hn
  exact Set.disjoint_left.mp ht ⟨fun _ h => hv (.inl h), hn⟩
    (mem_iInter₂.mpr (fun x hx => hv (.inr ⟨x, hx, rfl⟩)))

lemma normal_of_finite {D : Set K} (h : ∀ E ⊆ D, E.Finite → NormalSet (A ∪ E)) :
    NormalSet (A ∪ D) := by
  intro z hz
  obtain ⟨E, hf, he, hz'⟩ := exists_regular_finite hz
  exact Subring.closure_mono (union_subset_union_right _ he) (h E he hf hz')

/-- If `z` is regular in the part where all elements of `M` are units,
after multiplying by a denominator in `M` it is regular everywhere. -/
lemma regular_clear (M : Submonoid K) (hm : ∀ d ∈ M, d ∈ regular (over A))
    (hz : ∀ v ∈ over A, (∀ d ∈ M, d⁻¹ ∈ v.1) → z ∈ v.1) :
    ∃ d ∈ M, z * d ∈ regular (over A) := by
  by_cases h0 : 0 ∈ M
  · exact ⟨0, h0, by simp⟩
  have hp (v) (hv : v ∈ over A) : ∃ d : M, z * d ∈ v.1 := by
    let B : Subring K := {
      carrier := {x | ∃ d : M, x * d ∈ v.1}
      zero_mem' := ⟨1, by simp⟩
      one_mem' := ⟨1, by simp⟩
      add_mem' := by
        rintro x y ⟨d, h⟩ ⟨e, g⟩
        refine ⟨d * e, ?_⟩
        convert add_mem (mul_mem h (hm _ e.2 v hv)) (mul_mem g (hm _ d.2 v hv)) using 1
        rw [Submonoid.coe_mul]; ring
      mul_mem' := by
        rintro x y ⟨d, h⟩ ⟨e, g⟩
        refine ⟨d * e, ?_⟩
        rw [Submonoid.coe_mul, mul_mul_mul_comm]
        exact mul_mem h g
      neg_mem' := by
        rintro x ⟨d, h⟩; exact ⟨d, by rw [neg_mul]; exact neg_mem h⟩ }
    have le : v.1.toSubring ≤ B := fun _ h => ⟨1, by simpa⟩
    exact hz ⟨v.1.ofLE B le⟩ (fun _ h => le (hv h)) fun d hd =>
      ⟨⟨_, hd⟩, by simp [inv_mul_cancel₀ (show d ≠ 0 from fun e => h0 (e ▸ hd))]⟩
  let U (d : M) : Set (over A) := Subtype.val ⁻¹' basic (z * d)
  have mono (d e : M) : U d ⊆ U (d * e) := by
    intro v h
    change z * _ ∈ v.1.1
    rw [Submonoid.coe_mul, ← mul_assoc]
    exact mul_mem h (hm _ e.2 v.1 v.2)
  obtain ⟨d, h⟩ := isCompact_univ.elim_directed_cover U
    (fun d => (isOpen_basic _).preimage continuous_subtype_val)
    (fun v _ => mem_iUnion.mpr (hp v.1 v.2))
    (fun d e => ⟨_, mono d e, by rw [mul_comm]; exact mono e d⟩)
  exact ⟨d, d.2, fun v hv => h (mem_univ ⟨v, hv⟩)⟩

lemma regular_clear_pow (hx : x ∈ regular (over A))
    (hz : ∀ v ∈ over A, x⁻¹ ∈ v.1 → z ∈ v.1) :
    ∃ n : ℕ, z * x ^ n ∈ regular (over A) := by
  obtain ⟨_, ⟨n, rfl⟩, h⟩ := regular_clear (.powers x)
    (by rintro _ ⟨n, rfl⟩; exact pow_mem hx n)
    (fun v hv g => hz v hv (g x (Submonoid.mem_powers x)))
  exact ⟨n, h⟩

/-! ## Local membership -/

variable {C : Subring K}

lemma mem_of_local (h : ∀ B : Subring K, [IsLocalRing B] → C ≤ B → x ∈ B) : x ∈ C := by
  by_contra hn
  let I : Ideal C := {
    carrier := {r | x * r ∈ C}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      change x * ((a : K) + b) ∈ C
      rw [mul_add]
      exact add_mem ha hb
    smul_mem' := by
      intro a b hb
      change x * ((a : K) * b) ∈ C
      rw [mul_left_comm]
      exact mul_mem a.2 hb }
  obtain ⟨P, _, hP⟩ := Ideal.exists_le_maximal I (by
    intro e; apply hn
    have : (1 : C) ∈ I := e ▸ Submodule.mem_top
    simpa using (show x * ((1 : C) : K) ∈ C from this))
  let B := (LocalSubring.ofPrime C P).toSubring
  have hx : x ∈ B := h _ (LocalSubring.le_ofPrime C P)
  obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj P.primeCompl (⟨_, hx⟩ : B)
  apply s.2
  apply hP
  change x * (s.1 : K) ∈ C
  rw [show x * (s.1 : K) = a from congrArg Subtype.val e]
  exact a.2

lemma inv_mem_of_unit (x : C) (h : IsUnit x) : (x : K)⁻¹ ∈ C := by
  obtain ⟨y, hy⟩ := h.exists_right_inv
  have : (x : K) * y = 1 := congrArg Subtype.val hy
  rw [inv_eq_of_mul_eq_one_right this]
  exact y.2

/-- `z` regular after adding a generator `x`; if `x` may be eliminated locally via
denominator `d`, membership of `z` locally follows from normality without `x`. -/
lemma NormalSet.eliminate (h : NormalSet A) (hC : A ⊆ C)
    (hz : z ∈ regular (over (insert x A)))
    (d : C) (hu : IsUnit d) (hd : (d : K) ∈ regular (over A))
    (hdx : x * d ∈ regular (over A)) : z ∈ C := by
  have h0 : (d : K) ≠ 0 := (hu.map C.subtype).ne_zero
  obtain ⟨n, hn⟩ := regular_clear_pow hd (z := z) (by
    intro v hv hi
    apply hz v
    exact insert_subset_iff.mpr ⟨by
      simpa [mul_assoc, h0] using mul_mem (hdx v hv) hi, hv⟩)
  have := mul_mem (Subring.closure_le.mpr hC (h hn)) (pow_mem (inv_mem_of_unit d hu) n)
  simpa [mul_assoc, ← mul_pow, h0] using this

/-! ## Normalizing finite families over a valuation ring -/

lemma exists_normalizer (V : ValuationSubring K) {ι : Type*} (s : Finset ι)
    (f : ι → K) (h : ∃ i ∈ s, f i ≠ 0) :
    ∃ c : K, (∀ i ∈ s, c * f i ∈ V) ∧ ∃ i ∈ s, c * f i = 1 := by
  obtain ⟨i, hi, h0⟩ := h
  obtain ⟨j, hj, g⟩ := s.exists_max_image (fun k => V.valuation (f k)) ⟨i, hi⟩
  have hn : f j ≠ 0 := by
    obtain ⟨a, ha⟩ := (V.valuation_le_iff _ _).mp (g i hi)
    intro e; exact h0 (by rw [← ha, e, mul_zero])
  refine ⟨_, ?_, j, hj, inv_mul_cancel₀ hn⟩
  intro k hk
  obtain ⟨a, ha⟩ := (V.valuation_le_iff _ _).mp (g k hk)
  rw [← ha, mul_left_comm, inv_mul_cancel₀ hn, mul_one]
  exact a.2

/-! ## Algebraic extensions -/

open Polynomial

/-- A partition of unity adapted to the cut at `x`: `1 = x*p + q/x`.
Its pieces are automatically regular everywhere. In particular any
local overring of the ring of everywhere regular elements contains `x` or `1/x`. -/
def HasCutPartition (A : Set K) (x : K) : Prop :=
  ∃ p ∈ regular (over (insert x A)), ∃ q ∈ regular (over (insert x⁻¹ A)),
    x * p + x⁻¹ * q = 1

lemma HasCutPartition.regular (h : HasCutPartition A x) :
    ∃ a ∈ regular (over A), ∃ b ∈ regular (over A), a + b = 1 ∧
      x⁻¹ * a ∈ regular (over A) ∧ x * b ∈ regular (over A) := by
  obtain ⟨p, hp, q, hq, e⟩ := h
  have hx : x ≠ 0 := by rintro rfl; simp at e
  let a := x * p
  let b := x⁻¹ * q
  have both (v) (hv : v ∈ over A) : a ∈ v.1 ∧ b ∈ v.1 ∧ x⁻¹ * a ∈ v.1 ∧ x * b ∈ v.1 := by
    obtain (g | g) := v.1.mem_or_inv_mem x
    · have hp' := hp v (insert_subset_iff.mpr ⟨g, hv⟩)
      have ha : a ∈ v.1 := mul_mem g hp'
      have hb : b ∈ v.1 := by
        simpa [← show a + b = 1 from e] using sub_mem (one_mem v.1) ha
      exact ⟨ha, hb, by simpa [a, hx], mul_mem g hb⟩
    · have hq' := hq v (insert_subset_iff.mpr ⟨g, hv⟩)
      have hb : b ∈ v.1 := mul_mem g hq'
      have ha : a ∈ v.1 := by
        simpa [← show a + b = 1 from e] using sub_mem (one_mem v.1) hb
      exact ⟨ha, hb, mul_mem g ha, by simpa [b, hx]⟩
  exact ⟨a, fun v hv => (both v hv).1, b, fun v hv => (both v hv).2.1, e,
    fun v hv => (both v hv).2.2.1, fun v hv => (both v hv).2.2.2⟩

lemma mem_of_mul_unit {a : C} (ha : IsUnit a) (h : x * a ∈ C) : x ∈ C := by
  have hn : (a : K) ≠ 0 := (ha.map C.subtype).ne_zero
  simpa [mul_assoc, hn] using mul_mem h (inv_mem_of_unit a ha)

lemma HasCutPartition.local [IsLocalRing C] (h : HasCutPartition A x)
    (hC : RZ.regular (over A) ≤ C) :
    x ∈ C ∨ x⁻¹ ∈ C := by
  obtain ⟨a, ha, b, hb, e, ha', hb'⟩ := h.regular
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one (a := (⟨a, hC ha⟩ : C)) (b := ⟨b, hC hb⟩)
    (Subtype.ext e)).symm.imp (fun h => mem_of_mul_unit h (hC hb')) (fun h => mem_of_mul_unit h (hC ha'))

lemma partition_of_relation (hx : x ≠ 0) (s : Finset ℕ) (c : ℕ → K)
    (hc : ∀ i ∈ s, c i ∈ A) (h : ∃ i ∈ s, c i = 1)
    (hs : ∑ i ∈ s, c i * x ^ i = 0) :
    HasCutPartition A x := by
  obtain ⟨i, hi, hi'⟩ := h
  let R (x : K) := regular (over (insert x A))
  let G (x : K) := (R x).toAddSubgroup.map (AddMonoidHom.mulLeft x)
  suffices h : (1 : K) ∈ G x ⊔ G x⁻¹ by
    obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, e⟩ := AddSubgroup.mem_sup.mp h
    exact ⟨p, hp, q, hq, e⟩
  rw [← s.add_sum_erase _ hi, hi', one_mul] at hs
  have he := congrArg (fun y => y * (x ^ i)⁻¹) hs
  beta_reduce at he
  rw [add_mul, mul_inv_cancel₀ (pow_ne_zero i hx), Finset.sum_mul, zero_mul] at he
  rw [eq_neg_of_add_eq_zero_left he]
  refine neg_mem (sum_mem fun j hj => ?_)
  have mem (y : K) (n : ℕ) : c j * y ^ (n+1) ∈ G y :=
    ⟨c j * y ^ n, (R y).mul_mem
      (subset_regular_over _ (.inr (hc _ (Finset.mem_of_mem_erase hj))))
      (pow_mem (subset_regular_over _ (mem_insert _ _)) n),
      by change y * _ = _; ring⟩
  rw [mul_assoc]
  obtain h | h := lt_or_gt_of_ne (Finset.mem_erase.mp hj).1
  · apply (show G x⁻¹ ≤ _ from le_sup_right)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show x ^ j * (x ^ (j+n+1))⁻¹ = x⁻¹ ^ (n+1) by rw [add_assoc, pow_add, inv_pow]; field_simp]
    exact mem x⁻¹ n
  · apply (show G x ≤ _ from le_sup_left)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show x ^ (i+n+1) * (x ^ i)⁻¹ = x^(n+1) by rw [add_assoc, pow_add]; field_simp]
    exact mem x n

lemma partition_algebraic {k : Type*} [Field k] [Algebra k K] (V : ValuationSubring k)
    (halg : IsAlgebraic k x) (hx : x ≠ 0) :
    HasCutPartition (algebraMap k K '' V) x := by
  obtain ⟨p, hp, e⟩ := halg
  rw [aeval_eq_sum_range] at e
  let s := Finset.range (p.natDegree + 1)
  obtain ⟨a, ha, i, hi, hi'⟩ := exists_normalizer V s p.coeff
    ⟨p.natDegree, by simp [s], leadingCoeff_ne_zero.mpr hp⟩
  refine partition_of_relation hx s (fun j => algebraMap k K (a * p.coeff j))
    (fun j hj => mem_image_of_mem _ (ha j hj)) ⟨i, hi, by rw [hi', map_one]⟩ ?_
  simp only [Algebra.smul_def] at e
  simp only [map_mul, mul_assoc, ← Finset.mul_sum, s, e, mul_zero]

lemma GoodCuts.of_partitions (h : ∀ x : K, x ≠ 0 → HasCutPartition A x) :
    GoodCuts (regular (over A) : Set K) univ where
  inv _ := trivial
  detect _ _ h x := h x trivial
  normal := by
    intro D _ x hx
    apply mem_of_local
    intro B _ hB
    have g := Subring.closure_le.mp hB
    have le : regular (over A) ≤ B := fun _ hx => g (.inl hx)
    have val (y : K) : y ∈ B ∨ y⁻¹ ∈ B := by
      obtain rfl | hn := eq_or_ne y 0
      · exact .inl (zero_mem _)
      · exact (h y hn).local le
    exact hx ⟨ValuationSubring.ofSubring B val⟩ g

/-- Algebraic extension with valuation base gives good cuts. -/
lemma GoodCuts.algebraic {k : Type*} [Field k] [Algebra k K]
    [Algebra.IsAlgebraic k K] (V : ValuationSubring k) :
    GoodCuts (regular (over (algebraMap k K '' V)) : Set K) univ :=
  .of_partitions fun _ => partition_algebraic V (Algebra.IsAlgebraic.isAlgebraic _)

/-! ## The field of constants -/

lemma mem_regular_range (R : Type*) [CommRing R] [Algebra R K] :
    x ∈ regular (over (range (algebraMap R K))) ↔ IsIntegral R x := by
  let B : Subalgebra R K := ⊥
  rw [show range (algebraMap R K) = (B.toSubring : Set K) by ext; exact Iff.rfl,
    mem_regular_over_subring]
  change IsIntegral B x ↔ _
  exact ⟨isIntegral_trans _, fun h => h.tower_top⟩

lemma mem_range_of_isIntegral {k : Type*} [Field k] [IsAlgClosed k] [Algebra k K]
    (hx : IsIntegral k x) : x ∈ range (algebraMap k K) :=
  show x ∈ (⊥ : IntermediateField k K) from
    hx.mem_intermediateField_of_minpoly_splits ((IsAlgClosed.splits _).map _)

lemma mem_regular_base_iff {k : Type*} [Field k] [IsAlgClosed k]
    (f : k →+* K) (V : ValuationSubring k) :
    x ∈ regular (over (f '' V)) ↔ x ∈ f '' V := by
  refine ⟨fun hx => ?_, fun hx => subset_regular_over _ hx⟩
  let := f.toAlgebra
  obtain ⟨a, rfl⟩ := mem_range_of_isIntegral ((mem_regular_range k).mp
    (regular_anti (over_anti (image_subset_range _ _)) hx))
  refine ⟨a, ?_, rfl⟩
  change a ∈ V.toSubring
  rw [← regular_over_valuation, regular_restrict_over f]
  exact hx
/-! ## The rational line

Take for cuts ratios of linear forms. -/

namespace Line

open IntermediateField

variable (k : Type*) [Field k] [Algebra k K]
local notation "ι" => algebraMap k K

def cuts (t : K) : Set K :=
  {x | ∃ a b c d : k, (ι a * t + ι b) / (ι c * t + ι d) = x}

variable {k} {t : K}

lemma inv_mem (h : x ∈ cuts k t) : x⁻¹ ∈ cuts k t := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  exact ⟨c,d,a,b, (inv_div ..).symm⟩

lemma linear_mem (a b : k) : ι a * t + ι b ∈ cuts k t := ⟨a,b,0,1, by simp⟩

lemma const_mem (a : k) : ι a ∈ cuts k t := by simpa using linear_mem (t := t) 0 a

/-! ### Detection

If comparisons by `x/y ∈ B` are total on linear polynomials, their
"weights" are very simple—even without knowing `B` local. For monic
linear polynomials `x,y`, if their weights are different, the larger must
equal the weight of the difference. Thus except for constant weights
there is at most one weight. -/

section detection
variable {B : Subring K}

private def Same (B : Subring K) (x y : K) : Prop := x / y ∈ B ∧ y / x ∈ B

private lemma Same.self (hx : x ≠ 0) : Same B x x := by simp [Same, hx]

private lemma Same.mul {x' y'} (h : Same B x y) (g : Same B x' y') :
    Same B (x*x') (y*y') := by
  rw [Same, ← div_mul_div_comm, ← div_mul_div_comm]
  exact ⟨mul_mem h.1 g.1, mul_mem h.2 g.2⟩

private lemma Same.div {x' y'} (h : Same B x y) (g : Same B x' y') :
    Same B (x/x') (y/y') := by
  rw [div_eq_mul_inv x, div_eq_mul_inv y]
  apply h.mul
  simpa [Same, div_eq_mul_inv, mul_comm, and_comm] using g

variable (hB : ∀ z ∈ cuts k t, z ∈ B ∨ z⁻¹ ∈ B)

include hB in
private lemma same_diff (a b : k)
    (hx : t + ι a ≠ 0) (hy : t + ι b ≠ 0)
    (h : (t + ι a)/(t + ι b) ∉ B) :
    ∃ c : k, c ≠ 0 ∧ Same B (t + ι a) (ι c) := by
  let x := t + ι a
  let y := t + ι b
  have ne : a - b ≠ 0 := fun e => h (by rw [sub_eq_zero.mp e, div_self hy]; exact one_mem _)
  refine ⟨_, ne, ?_⟩
  have e : ι (a - b) = x - y := by simp [x,y]
  have hd : x - y ≠ 0 := e ▸ ((map_ne_zero ι).mpr ne)
  have h₁ := (hB (x/y) ⟨1,a,1,b, by simp [x,y]⟩).resolve_left h
  have h₂ := (hB ((x-y)/y) ⟨0,a-b,1,b, by simp [x,y]⟩).resolve_left
    (fun g => h (by simpa only [x,y, sub_div, div_self hy, sub_add_cancel] using add_mem g (one_mem _)))
  rw [inv_div] at h₁ h₂
  rw [e]
  change Same B x (x-y)
  exact ⟨by
      simpa only [← add_div, sub_add_cancel] using
        add_mem (show (x-y)/(x-y) ∈ B from by rw [div_self hd]; exact one_mem _) h₂,
    by rw [sub_div, div_self hx]; exact sub_mem (one_mem _) h₁⟩

variable [IsAlgClosed k]

include hB in
lemma detect (ht : t ∉ range ι) (hgen : k⟮t⟯ = ⊤) (x : K) : x ∈ B ∨ x⁻¹ ∈ B := by
  have hn (b : k) : t + ι b ≠ 0 := fun e => ht ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left e).symm⟩
  let const (b : k) := ∃ c : k, c ≠ 0 ∧ Same B (t + ι b) (ι c)
  obtain ⟨a, ha⟩ : ∃ a, ∀ b, const b ∨ Same B (t + ι b) (t + ι a) := by
    by_cases h : ∀ b, const b
    · exact ⟨0, fun b => .inl (h b)⟩
    obtain ⟨a, ha⟩ := not_forall.mp h
    refine ⟨a, fun b => or_iff_not_imp_left.mpr fun hb => ?_⟩
    exact ⟨by_contra fun e => hb (same_diff hB b a (hn b) (hn a) e),
      by_contra fun e => ha (same_diff hB a b (hn a) (hn b) e)⟩
  let y := t + ι a
  have hy : y ≠ 0 := hn a
  have poly (p : k[X]) (hp : aeval t p ≠ 0) :
      ∃ (c : k) (m : ℤ), c ≠ 0 ∧ Same B (aeval t p) (ι c * y ^ m) := by
    have hs := IsAlgClosed.splits p
    induction hs using Submonoid.closure_induction with
    | mem p h =>
      rcases h with (⟨b,rfl⟩ | ⟨b,rfl⟩)
      · exact ⟨b, 0, by simpa using hp, by simpa using (Same.self (B := B) hp)⟩
      · obtain (⟨c,hc,h⟩ | h) := ha b
        · exact ⟨c, 0, hc, by simpa⟩
        · exact ⟨1, 1, one_ne_zero, by simpa⟩
    | one => exact ⟨1, 0, one_ne_zero, by simp [Same]⟩
    | mul p q _ _ i j =>
      rw [map_mul] at hp ⊢
      obtain ⟨c,m,hc,h⟩ := i (left_ne_zero_of_mul hp)
      obtain ⟨d,n,hd,g⟩ := j (right_ne_zero_of_mul hp)
      exact ⟨c*d, m+n, mul_ne_zero hc hd, by rw [map_mul, zpow_add₀ hy, mul_mul_mul_comm]; exact h.mul g⟩
  obtain rfl | hx := eq_or_ne x 0
  · exact .inl (zero_mem _)
  obtain ⟨c,m,hc,g⟩ : ∃ (c : k) (m : ℤ), c ≠ 0 ∧ Same B x (ι c * y ^ m) := by
    obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff k x).mp (hgen ▸ (show x ∈ (⊤ : IntermediateField k K) from trivial))
    obtain ⟨hp,hq⟩ := div_ne_zero_iff.mp hx
    obtain ⟨c,m,hc,h⟩ := poly p hp
    obtain ⟨d,n,hd,g⟩ := poly q hq
    exact ⟨c/d, m-n, div_ne_zero hc hd, by
      rw [map_div₀, zpow_sub₀ hy, div_mul_div_comm]
      exact h.div g⟩
  let z := ι c * y ^ m
  have hz : z ≠ 0 := mul_ne_zero ((map_ne_zero ι).mpr hc) (zpow_ne_zero _ hy)
  suffices z ∈ B ∨ z⁻¹ ∈ B by
    change Same B x z at g
    obtain h | h := this
    · exact .inl (by simpa [hz] using mul_mem g.1 h)
    · exact .inr (by simpa [div_eq_mul_inv, ← mul_assoc, hz] using mul_mem h g.2)
  obtain ⟨w,n,hw,e⟩ : ∃ w : K, ∃ n : ℕ, w ∈ cuts k t ∧ w ^ n = z := by
    cases m with
    | ofNat n =>
      cases n with
      | zero => exact ⟨_, 1, const_mem c, by simp [z]⟩
      | succ n =>
        obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.succ_pos n)
        exact ⟨ι d * y, _, by simpa [y,mul_add] using linear_mem (t := t) d (d*a), by
          rw [mul_pow, ← map_pow, hd, ← zpow_natCast]; rfl⟩
    | negSucc n =>
      obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.succ_pos n)
      exact ⟨ι d / y, _, ⟨0,d,1,a, by simp [y]⟩, by
        rw [div_pow, ← map_pow, hd]; exact (div_eq_mul_inv ..).trans (by simp [z, zpow_negSucc])⟩
  rw [← e, ← inv_pow]
  exact (hB w hw).imp (fun h => pow_mem h n) (fun h => pow_mem h n)

end detection

/-! ### Changing coordinate -/

lemma cuts_subset (hx : x ∈ cuts k t) : cuts k x ⊆ cuts k t := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  rintro _ ⟨e,f,g,h,rfl⟩
  obtain hd | hd := eq_or_ne (ι c * t + ι d) 0
  · rw [hd, div_zero, mul_zero, mul_zero, zero_add, zero_add, ← map_div₀]
    exact const_mem _
  · refine ⟨e*a+f*c, e*b+f*d, g*a+h*c, g*b+h*d, ?_⟩
    symm
    rw [← mul_div_mul_right _ _ hd]
    congr 1 <;> rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd] <;>
      simp only [map_add, map_mul] <;> ring

lemma fraction (hx : x ∈ cuts k t) (hn : x ∉ range ι) :
    ∃ a b c d : k, ι c * t + ι d ≠ 0 ∧ x * (ι c * t + ι d) = ι a * t + ι b := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  have h : ι c * t + ι d ≠ 0 := fun e => hn ⟨0, by rw [e, div_zero, map_zero]⟩
  exact ⟨_,_,_,_, h, div_mul_cancel₀ _ h⟩

lemma mem_cuts_symm (hx : x ∈ cuts k t) (hn : x ∉ range ι) : t ∈ cuts k x := by
  obtain ⟨a,b,c,d,hd,e⟩ := fraction hx hn
  have g (p q : k) (e : ι p * x = ι q) : ι p = 0 := by
    by_contra he
    exact hn ⟨q/p, by rw [map_div₀, ← e, mul_comm, mul_div_cancel_right₀ _ he]⟩
  have ne : ι c * x + ι (-a) ≠ 0 := by
    intro h
    rw [map_neg, ← sub_eq_add_neg, sub_eq_zero] at h
    have g₁ := g _ _ h
    have g₂ := g d b (by linear_combination e - t * h)
    exact hd (by rw [g₁,g₂, zero_mul, zero_add])
  exact ⟨-d,b,c,-a, (div_eq_iff ne).mpr (by simp only [map_neg]; linear_combination -e)⟩

lemma gen_of_cut (hgen : k⟮t⟯ = ⊤) (hx : x ∈ cuts k t) (hn : x ∉ range ι) :
    k⟮x⟯ = ⊤ := by
  apply top_unique
  rw [← hgen]
  apply adjoin_simple_le_iff.mpr
  obtain ⟨a,b,c,d,e⟩ := mem_cuts_symm hx hn
  rw [← e]
  exact div_mem
    (add_mem (mul_mem (k⟮x⟯.algebraMap_mem _) (mem_adjoin_simple_self k x)) (k⟮x⟯.algebraMap_mem _))
    (add_mem (mul_mem (k⟮x⟯.algebraMap_mem _) (mem_adjoin_simple_self k x)) (k⟮x⟯.algebraMap_mem _))

/-! ### The single-variable chart -/

lemma eval_mem (V : ValuationSubring k) (C : Subring K)
    (hV : ι '' V ⊆ C) (hx : x ∈ C) (p : V[X]) :
    aeval x p ∈ C := by
  induction p using Polynomial.induction_on' with
  | add _ _ i j => rw [map_add]; exact add_mem i j
  | monomial n c =>
    rw [aeval_monomial]
    exact mul_mem (hV ⟨_, c.2, rfl⟩) (pow_mem hx n)

lemma insert_subset_eval (V : ValuationSubring k) :
    insert x (ι '' V) ⊆ range (aeval x : V[X] →ₐ[V] K) := by
  refine insert_subset_iff.mpr ⟨⟨_, aeval_X _⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨_, aeval_C x (⟨_, ha⟩ : V)⟩

private lemma fraction_form (V : ValuationSubring k) (hgen : k⟮x⟯ = ⊤) (z : K) :
    ∃ p q : V[X], z = aeval x p / aeval x q := by
  let R := (aeval x : V[X] →ₐ[V] K).toRingHom.range
  let F := Subfield.closure (R : Set K)
  have h : insert x (ι '' V) ⊆ F :=
    fun _ h => Subfield.subset_closure (insert_subset_eval V h)
  let E : IntermediateField k K := {
    F with
    algebraMap_mem' := fun a => by
      obtain ha | ha := V.mem_or_inv_mem a
      · exact h (.inr ⟨_, ha, rfl⟩)
      · simpa using F.inv_mem (h (.inr ⟨_, ha, rfl⟩)) }
  have le : (⊤ : IntermediateField k K) ≤ E := by
    rw [← hgen]
    exact adjoin_simple_le_iff.mpr (h (mem_insert _ _))
  have := Subfield.mem_closure_iff.mp (show z ∈ F from le (mem_top))
  rw [Subring.closure_eq] at this
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, e⟩ := this
  exact ⟨p, q, e.symm⟩

lemma regular_single [IsAlgClosed k] (V : ValuationSubring k) (hgen : k⟮x⟯ = ⊤)
    (hn : x ∉ range ι) (hz : z ∈ regular (over (insert x (ι '' V)))) :
    ∃ p : V[X], aeval x p = z := by
  have ht : Transcendental k x := fun h => hn (mem_range_of_isIntegral h.isIntegral)
  let := (aeval x : V[X] →ₐ[V] K).toRingHom.toAlgebra
  have : FaithfulSMul V[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (transcendental_iff_injective.mp (ht.restrictScalars Subtype.val_injective))
  have : IsFractionRing V[X] K := IsFractionRing.of_field _ _ (fraction_form V hgen)
  have hi : IsIntegral V[X] z := (mem_regular_range _).mp
    (regular_anti (over_anti (insert_subset_eval V)) hz)
  exact IsIntegrallyClosed.isIntegral_iff.mp hi

/-- Subtract off the polar part at infinity, in the only case we need:
`z` regular on the `x` chart with the `x-a` inverted. -/
lemma polar [IsAlgClosed k] (V : ValuationSubring k) (hgen : k⟮x⟯ = ⊤)
    (hn : x ∉ range ι)
    (hz : ∀ v ∈ over (insert x (ι '' V)), (∀ a : V, (x - ι a)⁻¹ ∈ v.1) → z ∈ v.1) :
    ∃ p : V[X], ∀ v ∈ over (ι '' V), x ∉ v.1 → z - aeval x p ∈ v.1 := by
  let M := Submonoid.closure (range (fun a : V => x - ι a))
  have hm : M ≤ (regular (over (insert x (ι '' V)))).toSubmonoid := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨a, rfl⟩ v hv
    exact sub_mem (hv (mem_insert _ _)) (hv (.inr ⟨_, a.2, rfl⟩))
  let P (w : K) := ∃ p : V[X], ∀ v ∈ over (ι '' V), x ∉ v.1 → w - aeval x p ∈ v.1
  obtain ⟨d, hd, h⟩ := regular_clear M (fun _ g => hm g)
    (fun v hv hi => hz v hv fun a => hi _ (Submonoid.subset_closure ⟨a,rfl⟩))
  obtain ⟨p,hp⟩ := regular_single V hgen hn h
  have g : P (z*d) := ⟨p, by simp [hp]⟩
  clear h hp p hz
  change P z
  induction hd using Submonoid.closure_induction generalizing z with
  | one => simpa using g
  | mul d e _ _ i j =>
    rw [← mul_assoc] at g
    exact i (j g)
  | mem d hd =>
    obtain ⟨a,rfl⟩ := hd
    obtain ⟨p,hp⟩ := g
    obtain ⟨q,e⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := a)
    have e' := congrArg (aeval x) e
    simp only [map_sub, aeval_C, map_mul, aeval_X] at e'
    change aeval x p - ι (p.eval a : V) = (x - ι a) * aeval x q at e'
    refine ⟨q, fun v hv hx => ?_⟩
    have hi : (x - ι a)⁻¹ ∈ v.1 := (v.1.mem_or_inv_mem _).resolve_left fun h =>
      hx (by simpa using add_mem h (hv ⟨_, a.2, rfl⟩))
    have he : (z - aeval x q) * (x - ι a) ∈ v.1 := by
      rw [sub_mul, mul_comm (aeval x q), ← e', sub_sub_eq_add_sub, add_sub_right_comm]
      exact add_mem (hp v hv hx) (hv ⟨_, (p.eval a).2, rfl⟩)
    have hne : x - ι a ≠ 0 := sub_ne_zero.mpr fun e => hn ⟨_, e.symm⟩
    simpa [mul_assoc, hne] using mul_mem he hi

/-! ### Bilinear relation -/

lemma primitive_relation (V : ValuationSubring k) (h : y ∈ cuts k x)
    (hn : y ∉ range ι) :
    ∃ a b c d : V, y * (ι c * x + ι d) = ι a * x + ι b ∧
      (a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) := by
  classical
  obtain ⟨a,b,c,d,h,e⟩ := fraction h hn
  obtain ⟨s,hs,i,hi,hi'⟩ := exists_normalizer V {a,b,c,d} (fun i => i) (by
    obtain rfl | hc := eq_or_ne c 0
    · exact ⟨d, by simp, by rintro rfl; simp at h⟩
    · exact ⟨c, by simp, hc⟩)
  refine ⟨⟨_, hs a (by simp)⟩, ⟨_, hs b (by simp)⟩, ⟨_, hs c (by simp)⟩,
    ⟨_, hs d (by simp)⟩, ?_, ?_⟩
  · simp only [map_mul]
    linear_combination ι s * e
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact .inl (Subtype.ext hi')
    · exact .inr (.inl (Subtype.ext hi'))
    · exact .inr (.inr (.inl (Subtype.ext hi')))
    · exact .inr (.inr (.inr (Subtype.ext hi')))

private lemma node_unit {R : Type*} [CommRing R] [IsLocalRing R]
    {a b c d x y : R} (e : y * (c*x+d) = a*x+b)
    (hprim : a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1)
    (hx : ¬ IsUnit (c*y-a)) (hy : ¬ IsUnit (c*x+d)) : IsUnit c := by
  by_contra hc
  let I := IsLocalRing.maximalIdeal R
  have ha : a ∈ I := by
    simpa using sub_mem (I.mul_mem_right y hc) (show c*y-a ∈ I from hx)
  have hb : b ∈ I := by
    simpa [e] using sub_mem (I.mul_mem_left y hy) (I.mul_mem_right x ha)
  have hd : d ∈ I := by
    simpa using sub_mem (show c*x+d ∈ I from hy) (I.mul_mem_right x hc)
  obtain rfl|rfl|rfl|rfl := hprim
  · exact ha isUnit_one
  · exact hb isUnit_one
  · exact hc isUnit_one
  · exact hd isUnit_one

/-! ### Multivariable chart

Prove normality by induction on the number of generators. Here is the local
step. We test membership of a regular element `z` in a local overring `C`.
We can assume `V` includes all constants of `C`. If some generator is redundant
locally, normality after deleting that generator suffices.

If none can be deleted, for any two generators `x,y` we use a primitive
bilinear relation `y*(c*x+d)=a*x+b`. Neither partial derivative can be a unit in
`C`. Thus necessarily `c` is a unit of `V`. In particular on the `x` chart after
inverting the `x-a` all the other generators are regular, hence so is `z`.
Subtract a polynomial in `x` to extend over the points at infinity. Then
we may delete `x`. -/

private lemma local_step [IsAlgClosed k] (hgen : k⟮t⟯ = ⊤)
    {D : Set K} (hD : D ⊆ cuts k t) (hn : D.Nonempty)
    (V : ValuationSubring k) (C : Subring K) [IsLocalRing C]
    (hV : ∀ a, a ∈ V ↔ ι a ∈ C) (hC : D ⊆ C)
    (ih : ∀ x ∈ D, NormalSet (ι '' V ∪ (D \ {x})))
    (hz : z ∈ regular (over (ι '' V ∪ D))) : z ∈ C := by
  by_contra hbad
  let B (x) := ι '' V ∪ (D \ {x})
  have hbase : ι '' V ⊆ C := by rintro _ ⟨_, h, rfl⟩; exact (hV _).mp h
  have hB (x) : B x ⊆ C := union_subset hbase (sdiff_subset.trans hC)
  have cover (x) : ι '' V ∪ D ⊆ insert x (B x) := by unfold B; grind
  have denom (x) (hx : x ∈ D) (d : C)
      (h : ∀ v ∈ over (B x), (d : K) ∈ v.1 ∧ x * d ∈ v.1) : ¬ IsUnit d :=
    fun hu => hbad ((ih x hx).eliminate (hB x) (regular_anti (over_anti (cover x)) hz) d hu
      (fun v hv => (h v hv).1) (fun v hv => (h v hv).2))
  have nc (y) (hy : y ∈ D) : y ∉ range ι := by
    rintro ⟨a,rfl⟩
    refine denom _ hy 1 ?_ isUnit_one
    have ha := (hV a).mpr (hC hy)
    intro v hv
    exact ⟨one_mem _, mul_mem (hv (.inl ⟨_, ha, rfl⟩)) (one_mem _)⟩
  let φ := ((ι).comp V.subtype).codRestrict C (fun a => (hV _).mp a.2)
  have memB (a : V) {w : RZ K} {x} (hw : w ∈ over (B x)) : ι a ∈ w.1 :=
    hw (.inl ⟨_, a.2, rfl⟩)
  obtain ⟨x,hx⟩ := hn
  have pol : ∃ p : V[X], ∀ v ∈ over (ι '' V), x ∉ v.1 → z - aeval x p ∈ v.1 := by
    apply polar V (gen_of_cut hgen (hD hx) (nc x hx)) (nc x hx)
    intro v hv hv'
    obtain ⟨hxv, hv⟩ := insert_subset_iff.mp hv
    refine hz v (union_subset hv ?_)
    intro y hy
    obtain rfl | ne := eq_or_ne x y
    · exact hxv
    obtain ⟨a,b,c,d,e,hprim⟩ := primitive_relation V
      (cuts_subset (mem_cuts_symm (hD hx) (nc x hx)) (hD hy)) (nc y hy)
    let X : C := ⟨x,hC hx⟩
    let Y : C := ⟨y,hC hy⟩
    have uc : IsUnit (φ c) := by
      refine node_unit (x := X) (y := Y) (a := φ a) (b := φ b) (d := φ d)
        (Subtype.ext e) ?_ (denom x hx _ ?_) (denom y hy _ ?_)
      · rcases hprim with rfl|rfl|rfl|rfl <;> simp
      · intro w hw
        have wy := hw (.inr ⟨hy, ne.symm⟩)
        change ι c * y - ι a ∈ w.1 ∧ x * (ι c * y - ι a) ∈ w.1
        rw [show x * (ι c * y - ι a) = ι b - y * ι d by linear_combination e]
        exact ⟨sub_mem (mul_mem (memB c hw) wy) (memB a hw),
          sub_mem (memB b hw) (mul_mem wy (memB d hw))⟩
      · intro w hw
        have wx := hw (.inr ⟨hx, ne⟩)
        exact ⟨add_mem (mul_mem (memB c hw) wx) (memB d hw),
          e ▸ add_mem (mul_mem (memB a hw) wx) (memB b hw)⟩
    have c0 : ι c ≠ 0 := (uc.map C.subtype).ne_zero
    have ci : (c : k)⁻¹ ∈ V := (hV _).mpr (by rw [map_inv₀]; exact inv_mem_of_unit (φ c) uc)
    have civ : (ι c)⁻¹ ∈ v.1 := by rw [← map_inv₀]; exact hv ⟨_, ci, rfl⟩
    let u : V := ⟨-((c : k)⁻¹ * d), neg_mem (mul_mem ci d.2)⟩
    have ex : ι c * x + ι d = ι c * (x - ι u) := by
      dsimp [u]
      rw [map_neg, map_mul, map_inv₀, sub_neg_eq_add, mul_add, mul_inv_cancel_left₀ c0]
    have nz : ι c * x + ι d ≠ 0 := by
      rw [ex]
      exact mul_ne_zero c0 (sub_ne_zero.mpr (fun e => nc x hx ⟨_, e.symm⟩))
    rw [← mul_inv_cancel_right₀ nz y, e, ex, mul_inv]
    exact mul_mem (add_mem (mul_mem (hv ⟨_, a.2, rfl⟩) hxv) (hv ⟨_, b.2, rfl⟩))
      (mul_mem civ (hv' u))
  obtain ⟨p,hp⟩ := pol
  have h : z - aeval x p ∈ C := by
    apply Subring.closure_le.mpr (hB x)
    apply ih x hx
    intro v hv
    have g : v ∈ over (ι '' V) := fun _ h => hv (.inl h)
    by_cases h : x ∈ v.1
    · exact sub_mem (hz v ((cover x).trans (insert_subset_iff.mpr ⟨h, hv⟩)))
        (eval_mem V _ g h p)
    exact hp v g h
  exact hbad (by simpa using add_mem h (eval_mem V C hbase (hC hx) p))

variable [IsAlgClosed k]

lemma normal_fin (hgen : k⟮t⟯ = ⊤)
    (V : ValuationSubring k) (D : Set K) (hD : D ⊆ cuts k t) (hf : D.Finite) :
    NormalSet (ι '' V ∪ D) := by
  induction D using (measure Set.ncard).wf.induction generalizing V with
  | h D ih =>
    obtain rfl | hn := D.eq_empty_or_nonempty
    · rw [union_empty]
      exact fun _ h => Subring.subset_closure ((mem_regular_base_iff _ _).mp h)
    intro z hz
    apply mem_of_local
    intro C _ hC
    obtain ⟨hV, hDC⟩ := union_subset_iff.mp (Subring.closure_le.mp hC)
    have le : V.toSubring ≤ C.comap ι := fun _ h => hV ⟨_, h, rfl⟩
    let W := V.ofLE _ le
    have vw : (V : Set k) ⊆ W := le
    refine local_step hgen hD hn W C (fun _ => Iff.rfl) hDC (fun x hx => ?_)
      (regular_anti (over_anti (union_subset_union (image_mono vw) subset_rfl)) hz)
    exact ih _ (ncard_lt_ncard (sdiff_singleton_ssubset.mpr hx) hf) W
      (sdiff_subset.trans hD) (hf.subset sdiff_subset)

lemma normal (hgen : k⟮t⟯ = ⊤) (V : ValuationSubring k) {D : Set K} (hD : D ⊆ cuts k t) :
    NormalSet (ι '' V ∪ D) :=
  normal_of_finite fun E h => normal_fin hgen V E (h.trans hD)

lemma goodCuts (ht : t ∉ range ι) (hgen : k⟮t⟯ = ⊤) (V : ValuationSubring k) :
    GoodCuts (ι '' V) (cuts k t) where
  inv := inv_mem
  detect _ _ h := detect h ht hgen
  normal _ h := normal hgen V h

end Line
end OAI.NumberTheory.Transcendence.RZ
