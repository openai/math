module

public import OAI.NumberTheory.Langlands.LubinTower
public import OAI.Algebra.Langlands.LubinPoly.Push
public import OAI.NumberTheory.Langlands.LocalFieldFinite
public import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import OAI.NumberTheory.Langlands.LocalFieldMonogenicity
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Fields at primitive Lubin levels

A level of index `n+1` has the predicted degree by the norm of a
primitive generator. We compute norms there with the resultant.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LubinTower

open Polynomial Algebra.Langlands.LubinPoly IntermediateField

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {π : Kˣ} (x : ℕ → AlgClosure K)

@[expose] def layer (n : ℕ) := K⟮x (n+1)⟯

instance (n : ℕ) : FiniteDimensional K (layer x n) :=
  adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)

@[expose] def point (n : ℕ) : layer x n := ⟨x (n+1), mem_adjoin_simple_self K _⟩

abbrev size (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] (n : ℕ) :=
  (resCard K - 1) * resCard K ^ n

variable {x} (hx : LubinTower π x)
include hx

theorem root (n : ℕ) :
    aeval (x (n+1)) (primitive (resCard K) (π : K) n) = 0 := by
  induction n with
  | zero =>
    rw [primitive, map_add, map_pow, aeval_X, aeval_C, hx.first, neg_add_cancel]
  | succ n ih =>
    rw [primitive, aeval_comp, F, map_add, map_pow, map_mul, aeval_X, aeval_C, hx.step, ih]

omit hx in
theorem le_uniformizer {y : K} (h : ‖y‖ < 1) : ‖y‖ ≤ ‖(uniformizer K : K)‖ := by
  rw [← ord_le_ord, ord_uniformizer]
  have := ord_pos.mpr h
  revert this
  induction ord K y with
  | top => intro; exact le_top
  | coe z =>
    intro hz
    have : 0 < z := WithTop.coe_lt_coe.mp hz
    exact WithTop.coe_le_coe.mpr (by omega)

theorem finrank_le (n : ℕ) :
    Module.finrank K (layer x n) ≤ size K n := by
  rw [layer, adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
  have h := minpoly.min K _ (monic_primitive (one_lt_resCard K) _ _) (hx.root n)
  simpa only [natDegree_primitive (one_lt_resCard K)]
    using natDegree_le_natDegree h

theorem size_le (n : ℕ) : size K n ≤ ramIndex K (layer x n) := by
  apply (pow_le_pow_iff_right_of_lt_one₀
    (norm_pos_iff.mpr (uniformizer (layer x n)).ne_zero)
    (norm_uniformizer_lt_one _)).mp
  rw [← norm_uniformizer_eq, ← hx.unif.norm_eq, ← hx.norm_level n]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (le_uniformizer (y := point x n) (hx.norm_lt_one _)) _

theorem finrank_layer (n : ℕ) :
    Module.finrank K (layer x n) = size K n := by
  refine le_antisymm (hx.finrank_le n) ((hx.size_le n).trans ?_)
  rw [← ramIndex_mul_resDegree]
  exact Nat.le_mul_of_pos_right _ (resDegree_pos ..)

theorem ram_layer (n : ℕ) : ramIndex K (layer x n) = size K n := by
  refine le_antisymm ?_ (hx.size_le n)
  rw [← hx.finrank_layer n, ← ramIndex_mul_resDegree]
  exact Nat.le_mul_of_pos_right _ (resDegree_pos ..)

theorem total (n : ℕ) : resDegree K (layer x n) = 1 :=
  mul_left_cancel₀ (ramIndex_pos K (layer x n)).ne' (by
    rw [ramIndex_mul_resDegree, mul_one, hx.finrank_layer, hx.ram_layer])

theorem isUnif_point (n : ℕ) : IsUnif (point x n) := by
  rw [IsUnif, ← ord_uniformizer (layer x n), ord_eq_ord]
  apply pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (ramIndex_pos K (layer x n)).ne' |>.mp
  rw [← norm_uniformizer_eq, hx.ram_layer n, ← hx.unif.norm_eq]
  exact hx.norm_level n

private theorem roots_layer (n : ℕ) :
    ((primitive (resCard K) (π : K) n).map (algebraMap K (AlgClosure K))).roots =
      Finset.univ.val.map fun σ : layer x n →ₐ[K] AlgClosure K => σ (point x n) := by
  have hp := monic_primitive (one_lt_resCard K) (π : K) n
  symm
  apply Multiset.eq_of_le_of_card_le
  · rw [Multiset.le_iff_subset]
    · intro y hy
      obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.mp hy
      rw [mem_roots (hp.map _).ne_zero, IsRoot, eval_map_algebraMap, aeval_algHom_apply]
      have e : aeval (point x n) (primitive (resCard K) (π : K) n) = 0 := by
        apply (show Function.Injective (layer x n).val from (layer x n).val.injective)
        rw [← aeval_algHom_apply, map_zero]
        exact hx.root n
      rw [e, map_zero]
    · apply Multiset.Nodup.map _ (Finset.nodup _)
      intro σ τ h
      apply adjoin_algHom_ext K
      rintro y rfl
      exact h
  · refine (card_roots' _).trans ?_
    rw [hp.natDegree_map, natDegree_primitive (one_lt_resCard K), Multiset.card_map]
    exact le_of_eq ((AlgHom.card _ _ _).trans (hx.finrank_layer n)).symm

theorem norm_eval (n : ℕ) (h : K[X]) :
    Algebra.norm K (aeval (point x n) h) =
      res (primitive (resCard K) (π : K) n) h := by
  apply (algebraMap K (AlgClosure K)).injective
  have hp := monic_primitive (one_lt_resCard K) (π : K) n
  rw [Algebra.norm_eq_prod_embeddings, ← res_map _ hp, res,
    resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    (hp.map _).leadingCoeff, one_pow, one_mul, hx.roots_layer, Multiset.map_map]
  simp only [Function.comp_def, eval_map_algebraMap, aeval_algHom_apply]
  rfl

theorem norm_neg_point (n : ℕ) :
    Algebra.norm K (-point x n) = (π : K) := by
  have hp := monic_primitive (one_lt_resCard K) (π : K) n
  apply (algebraMap K (AlgClosure K)).injective
  rw [Algebra.norm_eq_prod_embeddings, ← primitive_eval_zero (one_lt_resCard K) (π : K) n]
  rw [← eval_map_apply, map_zero, (IsAlgClosed.splits _).eq_prod_roots_of_monic (hp.map _),
    hx.roots_layer, Multiset.map_map, eval_multiset_prod]
  simp only [Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C, zero_sub, map_neg]
  rfl

open IsLocalRing

omit hx in
private theorem primitive_bound (t : integers K) (ht : IsUnif (t : K))
    (h : (integers K)[X]) (hh : residue _ (h.eval 0) ≠ 0) (n : ℕ) :
    ‖(integers K).subtype (res (primitive (resCard K) t n) h) - 1‖ ≤ ‖(t : K)‖ ^ (n+1) := by
  have hq := one_lt_resCard K
  let := Fintype.ofFinite (resField K)
  obtain ⟨m, hp, hm⟩ := FiniteField.card (resField K) (resChar K).val
  have : Fact (Nat.Prime (resChar K).val) := ⟨hp⟩
  have hm' : resCard K = (resChar K).val ^ (m : ℕ) :=
    Nat.card_eq_fintype_card.trans hm
  have hs (x : resField K) : x ^ resCard K = x := by
    rw [resCard, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have ht' : residue _ t = 0 := by
    rw [residue_eq_zero_iff, integers.mem_maximalIdeal]
    exact ht.norm_lt_one
  have hr (x) (hx : residue _ x = 0) : t ∣ x := by
    rw [integers.dvd_iff, ord_le_ord, ht.norm_eq]
    rw [residue_eq_zero_iff, integers.mem_maximalIdeal] at hx
    exact le_uniformizer hx
  let b := ((push (resCard K) t)^[n] h).eval 0
  have hb : ‖(b : K)‖ = 1 := by
    apply le_antisymm (show ‖(b : K)‖ ≤ 1 from b.prop)
    by_contra! e
    rw [← integers.mem_maximalIdeal, ← residue_eq_zero_iff] at e
    unfold b at e
    rw [← eval_map_apply, iterate_mod hq _ t ht' _ _ hm' hs, eval_map_apply] at e
    exact hh e
  have hd : t ^ (n+1) ∣ (res (primitive (resCard K) t n) h - 1) * b := by
    let j := (algebraMap K (AlgClosure K)).comp (integers K).subtype
    have hj : Function.Injective j := (algebraMap K (AlgClosure K)).injective.comp Subtype.val_injective
    unfold b
    rw [sub_mul, ratio hq j hj (fun _ => IsAlgClosed.splits _), one_mul, ← eval_sub]
    simpa using map_dvd (evalRingHom 0) (gain_iterate hq _ t ht' hr _ _ hm' hs h n)
  rw [integers.dvd_iff, ord_le_ord] at hd
  change ‖(_ - 1) * (b : K)‖ ≤ ‖(t : K) ^ (n+1)‖ at hd
  rwa [norm_mul, hb, mul_one, norm_pow] at hd

omit hx in
private theorem base_change {R S T U : Type}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U] [Algebra R S] [Algebra T U]
    (i : R →+* T) (j : S →+* U)
    (sq : ∀ x, algebraMap T U (i x) = j (algebraMap R S x))
    (h : R[X]) (x : S) : aeval (j x) (h.map i) = j (aeval x h) := by
  rw [← eval_map_algebraMap, Polynomial.map_map,
    show (algebraMap T U).comp i = j.comp _ from RingHom.ext sq,
    ← Polynomial.map_map, eval_map_apply, eval_map_algebraMap]

theorem bound_of_poly (n : ℕ) (z : integers (layer x n)) (hz : z.val = point x n)
    (h : (integers K)[X]) (y : integers (layer x n))
    (hy : aeval z h = y) (hu : ‖y.val‖ = 1) :
    ‖Algebra.norm K y.val - 1‖ ≤ ‖(π : K)‖^(n+1) := by
  have ht : residue _ z = 0 := by
    rw [residue_eq_zero_iff, integers.mem_maximalIdeal, hz]
    exact hx.norm_lt_one _
  have hc : residue _ (h.eval 0) ≠ 0 := by
    intro e
    have eq := base_change (residue _) (residue _) ResidueField.algebraMap_residue h z
    rw [ht, hy, ← eval_map_algebraMap, ← map_zero (algebraMap (resField K) (resField (layer x n))),
      eval_map_apply, ← map_zero (residue _), eval_map_apply, e, map_zero] at eq
    exact ((integers.mem_maximalIdeal.mp ((residue_eq_zero_iff _).mp eq.symm)).ne hu)
  let t : integers K := ⟨π, hx.unif.mem_integers⟩
  have hb := primitive_bound t hx.unif h hc n
  rw [← res_map _ (monic_primitive (one_lt_resCard K) t n), map_primitive] at hb
  have eq := base_change (integers K).subtype (integers _).subtype (fun _ => rfl) h z
  rw [hy, show (integers _).subtype z = _ from hz] at eq
  rw [← show _ = y.val from eq, hx.norm_eval]
  exact hb

/-- Norms of integers of absolute value one. -/
theorem bound (n : ℕ) (y : layer x n) (hy : ‖y‖ = 1) :
    ‖Algebra.norm K y - 1‖ ≤ ‖(π : K)‖^(n+1) := by
  let z : integers (layer x n) := ⟨point x n, (hx.isUnif_point n).mem_integers⟩
  let y' : integers (layer x n) := ⟨y, hy.le⟩
  have h : IntegralGen K z := IntegralGen.total (hx.total n) (hx.isUnif_point n)
  obtain ⟨h, hh⟩ := h.exists_polynomial y'
  exact hx.bound_of_poly n z rfl h y' hh hy

end OAI.NumberTheory.Langlands.LubinTower
