module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Short Hermite interpolation

Coefficient vectors of degree < deg p identified with jets at
roots of the split polynomial p. Also leading jets polynomial
construction for the single-tail lower bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits

open Module
open scoped Classical

open Polynomial

variable {L : Type} [Field L] {p : L[X]}

abbrev Hole (p : L[X]) := (z : ↥p.roots.toFinset) × Fin (rootMultiplicity z.val p)

lemma card_hole (hp : p.Splits) : Fintype.card (Hole p) = p.natDegree := by
  unfold Hole
  rw [Fintype.card_sigma, hp.natDegree_eq_card_roots]
  simp only [Fintype.card_fin, ← count_roots]
  rw [← Finset.attach_eq_univ, Finset.sum_attach _ (fun z => p.roots.count z)]
  exact Multiset.toFinset_sum_count_eq _

def jet (p : L[X]) : L[X] →ₗ[L] (Hole p → L) :=
  LinearMap.pi fun i => (lcoeff L i.2.val).comp (taylor i.1.val)

lemma jet_apply (q : L[X]) (i : Hole p) :
    jet p q i = (taylor i.1.val q).coeff i.2.val := rfl

lemma jet_eq_zero_of_dvd {q : L[X]} (h : p ∣ q) : jet p q = 0 := by
  by_cases hq : q = 0
  · simp [hq]
  funext i
  rw [jet_apply, Pi.zero_apply]
  apply coeff_eq_zero_of_lt_natTrailingDegree
  rw [taylor_apply, ← rootMultiplicity_eq_natTrailingDegree]
  refine i.2.isLt.trans_le ?_
  rw [← count_roots, ← count_roots]
  exact Multiset.le_iff_count.mp (roots.le_of_dvd hq h) _

lemma jet_mod (q : L[X]) : jet p (q %ₘ p) = jet p q := by
  rw [← sub_eq_zero, ← map_sub]
  exact jet_eq_zero_of_dvd (dvd_modByMonic_sub ..)

def cols (p q : L[X]) : Fin p.natDegree → L := fun i => q.coeff i.val

def hermiteMap (p : L[X]) :=
  (jet p).comp (degreeLT L p.natDegree).subtype

lemma hermite_bijective (hp : p.Splits) : Function.Bijective (hermiteMap p) := by
  suffices h : Function.Injective (hermiteMap p) by
    refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
    rw [(degreeLTEquiv ..).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, card_hole hp, Fintype.card_fin]
  rw [injective_iff_map_eq_zero]
  rintro ⟨q, hd⟩ (hq : jet p q = 0)
  ext : 1
  change q = 0
  by_contra ne
  rw [mem_degreeLT, degree_eq_natDegree ne,
    hp.natDegree_eq_card_roots] at hd
  refine (WithBot.coe_lt_coe.mp hd).not_ge ((Multiset.card_le_card ?_).trans (card_roots' q))
  refine Multiset.le_iff_count.mpr fun z => ?_
  by_contra! h
  have hz := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.zero_le _ |>.trans_lt h))
  rw [count_roots, rootMultiplicity_eq_natTrailingDegree, ← taylor_apply, count_roots] at h
  exact (trailingCoeff_nonzero_iff_nonzero.mpr ((taylor_eq_zero z q).not.mpr ne))
    (congrFun hq ⟨⟨z, hz⟩, ⟨_, h⟩⟩)

def hermite (hp : p.Splits) : (Fin p.natDegree → L) ≃ₗ[L] (Hole p → L) :=
  (degreeLTEquiv L _).symm.trans (.ofBijective _ (hermite_bijective hp))

lemma hermite_cols (hp : p.Splits) (q : L[X]) (hd : q.degree < p.natDegree) :
    hermite hp (cols p q) = jet p q := by
  change hermiteMap p ((degreeLTEquiv ..).symm
    ((degreeLTEquiv L p.natDegree) ⟨q, mem_degreeLT.mpr hd⟩)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma hermite_mod (hp : p.Splits) (hm : p.Monic) (j : ℕ) (i : Hole p) :
    hermite hp (cols p (X ^ j %ₘ p)) i =
      (j.choose i.2.val : L) * i.1.val ^ (j - i.2.val) := by
  rw [hermite_cols, jet_mod, jet_apply, taylor_coeff, ← monomial_one_right_eq_X_pow,
    hasseDeriv_monomial, eval_monomial, mul_one]
  exact (degree_modByMonic_lt _ hm).trans_le degree_le_natDegree

/-- Largest multiplicity minus one among roots on a specified locus
(`on`). Zero if no such root. -/
def excess (p : L[X]) (on : L → Prop) : ℕ :=
  (p.roots.toFinset.filter on).sup fun z => rootMultiplicity z p - 1

lemma le_excess {on : L → Prop} {z} (hz : z ∈ p.roots) (h : on z) :
    rootMultiplicity z p - 1 ≤ excess p on :=
  Finset.le_sup (f := fun z => rootMultiplicity z p - 1)
    (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz, h⟩)

lemma hit_excess {on : L → Prop} (h : 0 < excess p on) :
    ∃ z ∈ p.roots, on z ∧ excess p on < rootMultiplicity z p := by
  obtain ⟨z, hz, hi⟩ := Finset.lt_sup_iff.mp
    (show excess p on - 1 < excess p on by omega)
  rw [Finset.mem_filter, Multiset.mem_toFinset] at hz
  exact ⟨z, hz.1, hz.2, by omega⟩

section Witness

variable (p) (on : L → Prop)

/-- Special jets supported at top order `excess` on the locus. -/
def Pattern (m : ℕ) (H : L[X]) : Prop :=
  ∀ z ∈ p.roots, ∀ t, t < rootMultiplicity z p →
    (taylor z H).coeff t = if on z ∧ t = excess p on then z ^ m else 0

/-- Short polynomial realizing this jet pattern and with nonzero top
coefficient. -/
def Witness (m : ℕ) (H : L[X]) : Prop :=
  Pattern p on m H ∧ H.degree < p.natDegree ∧ H.coeff (p.natDegree - 1) ≠ 0

variable {p on}

lemma Pattern.shift {m H} (h : Pattern p on m H) : Pattern p on (m+1) (H * X) := by
  intro z hz t ht
  have e : (taylor z H * X).coeff t = 0 := by
    cases t with
    | zero => simp
    | succ t =>
      rw [coeff_mul_X, h z hz _ (by omega), ite_eq_right]
      rintro ⟨h₁, h₂⟩
      have := le_excess hz h₁
      omega
  rw [taylor_mul, taylor_X, mul_add, coeff_add, e, zero_add, coeff_mul_C, h z hz t ht]
  split <;> simp [pow_succ]

theorem witness_exists (hp : p.Splits) (h : 0 < excess p on) :
    ∃ m H, Witness p on m H := by
  obtain ⟨⟨q, hd⟩, hq⟩ := (hermite_bijective hp).2
    (fun i => if on i.1.val ∧ i.2.val = excess p on then i.1.val ^ 0 else 0)
  have h₀ : Pattern p on 0 q := by
    intro z hz t ht
    exact congrFun hq ⟨⟨z, Multiset.mem_toFinset.mpr hz⟩, ⟨t, ht⟩⟩
  have hall n : Pattern p on n (q * X ^ n) := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact ih.shift
  have ne : q ≠ 0 := by
    obtain ⟨z, hz, ho, ht⟩ := hit_excess h
    intro he
    have := h₀ z hz _ ht
    simp [he, ho] at this
  rw [mem_degreeLT, degree_eq_natDegree ne] at hd
  have lt : q.natDegree < p.natDegree := WithBot.coe_lt_coe.mp hd
  let m := p.natDegree - q.natDegree - 1
  refine ⟨m, _, hall m, ?_, ?_⟩
  · rw [degree_mul_X_pow, degree_eq_natDegree ne]
    exact_mod_cast (show q.natDegree + m < p.natDegree by omega)
  · rw [show p.natDegree - 1 = q.natDegree + m by omega, coeff_mul_X_pow, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr ne

variable {L' : Type} [Field L'] (f : L →+* L') {on' : L' → Prop}

private lemma mult_map (hp : p.Splits) {z} (hz : z ∈ p.roots) :
    rootMultiplicity (f z) (p.map f) = rootMultiplicity z p := by
  rw [← count_roots, hp.roots_map, Multiset.count_map_eq_count _ _ f.injective.injOn z hz,
    count_roots]

theorem excess_map (hp : p.Splits) (hon : ∀ z ∈ p.roots, on' (f z) ↔ on z) :
    excess (p.map f) on' = excess p on := by
  apply le_antisymm
  · refine Finset.sup_le fun w hw => ?_
    rw [Finset.mem_filter, Multiset.mem_toFinset, hp.roots_map, Multiset.mem_map] at hw
    rcases hw with ⟨⟨z, hz, rfl⟩, ho⟩
    rw [mult_map f hp hz]
    exact le_excess hz ((hon z hz).mp ho)
  · refine Finset.sup_le fun z hz => ?_
    rw [Finset.mem_filter, Multiset.mem_toFinset] at hz
    rw [← mult_map f hp hz.1]
    exact le_excess (by rw [hp.roots_map]; exact Multiset.mem_map.mpr ⟨_, hz.1, rfl⟩)
      ((hon z hz.1).mpr hz.2)

theorem Witness.map (hp : p.Splits) (hon : ∀ z ∈ p.roots, on' (f z) ↔ on z)
    {m H} (h : Witness p on m H) :
    Witness (p.map f) on' m (H.map f) := by
  rw [Witness, degree_map, natDegree_map, coeff_map]
  refine ⟨?_, h.2.1, (map_ne_zero f).mpr h.2.2⟩
  intro w hw
  rw [hp.roots_map, Multiset.mem_map] at hw
  rcases hw with ⟨z, hz, rfl⟩
  intro t ht
  rw [mult_map f hp hz] at ht
  rw [← map_taylor, coeff_map, h.1 z hz t ht, excess_map f hp hon, hon z hz]
  split <;> simp

end Witness
end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits
