module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Count.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Frobenius cycle tests

For every permutation π we test for that conjugacy class over a prime field.
A positive proportion of parameters, uniformly for large primes, individually
pass this test. We count ordered roots with descent twisted by π. To handle
fixed constant term: construct one descended tuple with prescribed product
by norm surjectivity. Move it by a bounded-degree family preserving product.
-/

noncomputable section
open Equiv Finset Module Polynomial
open scoped Classical

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Count.Frobenius

/-- Successful reduction: full degree and distinct roots permuted as desired. -/
@[expose] public def Test (F : Family) (σ : Perm (Fin F.d)) (q : Nat.Primes)
    (x : Fin F.n → ZMod q.val) : Prop :=
  (F.poly x).coeff F.d ≠ 0 ∧
  ∃ (L : Type) (_ : Fintype L) (_ : Field L) (_ : Algebra (ZMod q.val) L)
    (r : Fin F.d → L), Function.Injective r ∧
     (∀ i, aeval (r i) (F.poly x) = 0) ∧ ∀ i, r i ^ q.val = r (σ i)

open scoped Classical in
@[expose] public def hits (F : Family) (σ : Perm (Fin F.d)) (q : Nat.Primes) :=
  univ.filter (Test F σ q)

variable {K L : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
variable {d : ℕ} (ρ : Gal(L/K) →* Perm (Fin d))

def Desc (x : Fin d → L) : Prop := ∀ g i, g (x i) = x (ρ g i)

def twisted : Submodule K (Fin d → L) where
  carrier := {x | Desc ρ x}
  zero_mem' := fun g _ => map_zero g
  add_mem' hx hy g i := by rw [Pi.add_apply, map_add, hx, hy, Pi.add_apply]
  smul_mem' c _ hx g i := by rw [Pi.smul_apply, map_smul, hx, Pi.smul_apply]

def move (g : Gal(L/K)) (x : Fin d → L) (i) := g (x ((ρ g)⁻¹ i))

omit [Fintype K] [Fintype L] in
lemma move_mul (x) (g h : Gal(L/K)) (i) :
    move ρ (g*h) x (ρ g i) = g (move ρ h x i) := by
  simp [move]

omit [Fintype K] in
lemma separates {f : (Fin d → L) →ₗ[L] L} (h : ∀ x ∈ twisted ρ, f x = 0) :
    f = 0 := by
  refine LinearMap.ext fun x => ?_
  have hi := (linearIndependent_algHom_toLinearMap K L L).comp
    (fun g : Gal(L/K) => g.toAlgHom) AlgEquiv.coe_toAlgHom_injective
  classical
  let := Fintype.ofFinite Gal(L/K)
  have self : move ρ 1 x = x := by ext; simp [move]
  rw [← self]
  refine Fintype.linearIndependent_iff.mp hi (fun g => f (move ρ g x)) ?_ 1
  refine LinearMap.ext fun b => ?_
  rw [LinearMap.sum_apply]
  have eq := h (∑ g, g b • move ρ g x) (by
    intro g i
    rw [Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun j => ?_
    change g (j b * _) = _ * move ρ (g*j) x (ρ g i)
    rw [map_mul, move_mul]
    rfl)
  rw [map_sum] at eq
  refine Eq.trans (sum_congr rfl (fun g _ => ?_)) eq
  rw [map_smul]
  exact mul_comm ..

lemma many : Fintype.card K ^ d ≤ Fintype.card ↥(twisted ρ) := by
  let f : ((Fin d → L) →ₗ[L] L) →ₗ[L] (twisted ρ →ₗ[K] L) :=
    ⟨⟨fun u => (u.restrictScalars K).comp (twisted ρ).subtype,
        fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun u h =>
    separates ρ fun x hx => DFunLike.congr_fun h ⟨x,hx⟩
  have hd := LinearMap.finrank_le_finrank_of_injective hf
  conv_rhs => rw [Module.card_eq_pow_finrank (K := K)]
  apply Nat.pow_le_pow_right Fintype.card_pos
  simpa [Module.finrank_linearMap] using hd

lemma few {f : (Fin d → L) →ₗ[L] L} (hf : f ≠ 0) :
    #{x : twisted ρ | f x = 0} * Fintype.card K ≤ Fintype.card ↥(twisted ρ) := by
  have hex : ∃ y : twisted ρ, f y ≠ 0 := by
    by_contra! h
    exact hf (separates ρ fun x hx => h ⟨x,hx⟩)
  obtain ⟨y,hy⟩ := hex
  rw [← card_univ (α := K), ← card_product,
    ← card_univ (α := ↥(twisted ρ))]
  refine card_le_card_of_injOn (fun z => z.1 + z.2 • y) (fun _ _ => mem_univ _) ?_
  rintro ⟨x,a⟩ hx ⟨z,b⟩ hz (h : x + _ = z + _)
  simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and, and_true] at hx hz
  have hh := congrArg (fun v : twisted ρ => f v) h
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add,
    f.map_smul_of_tower, hx, hz, zero_add] at hh
  obtain rfl := smul_left_injective K hy hh
  obtain rfl := add_right_cancel h
  rfl

omit [Fintype L] in
lemma roots_bound (d : ℕ) (a : L) : #(nthRootsFinset d a) ≤ d :=
  (Multiset.toFinset_card_le _).trans (card_nthRoots ..)

def good (a : Fin d → L) : Finset (twisted ρ) :=
  {x | (∀ i, x.val i ≠ 0) ∧ Function.Injective (fun i => a i * x.val i ^ d)}

lemma good_card (hq : 2 * d^3 ≤ Fintype.card K) (hd : 0 < d)
    (a : Fin d → L) (ha : ∀ i, a i ≠ 0) :
    Fintype.card K ^ d ≤ 2 * #(good ρ a) := by
  let V := twisted ρ
  let s (i j : Fin d) := if i = j then ({0} : Finset L)
    else nthRootsFinset d (a j / a i)
  let f (i j : Fin d) (b : L) : (Fin d → L) →ₗ[L] L :=
    LinearMap.proj i - b • LinearMap.proj j
  have ne (i j) (b) (hb : b ∈ s i j) : f i j b ≠ 0 := by
    intro h
    have hh := DFunLike.congr_fun h (Pi.single i 1)
    by_cases e : i = j
    · have bh : b = 0 := by simpa [s,e] using hb
      simp [f,bh] at hh
    · simp [f,Ne.symm e] at hh
  let B i j := (s i j).biUnion fun b => {x : V | f i j b x = 0}
  let A := univ.biUnion fun ij : Fin d × Fin d => B ij.1 ij.2
  have count (i j) : #(B i j) * Fintype.card K ≤ d * Fintype.card ↥V := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    have hh : #(s i j) ≤ d := by
      unfold s
      split
      · rwa [card_singleton]
      · exact roots_bound ..
    exact (sum_le_card_nsmul _ _ _ (fun b hb => few ρ (ne i j b hb))).trans
      (Nat.mul_le_mul_right _ hh)
  have all : 2 * #A ≤ Fintype.card ↥V := by
    have h : #A * Fintype.card K ≤ d^3 * Fintype.card ↥V := by
      apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
      rw [sum_mul]
      exact (sum_le_card_nsmul _ _ _ (fun _ _ => count _ _)).trans
        (by simp; exact le_of_eq (by ring))
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := K))
    nlinarith
  have sub : Aᶜ ⊆ good ρ a := by
    intro x hx
    have he (i j b) (hb : b ∈ s i j) (hh : x.val i = b * x.val j) : False :=
      (mem_compl.mp hx) (mem_biUnion.mpr ⟨(i,j), mem_univ _,
        mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨mem_univ _, sub_eq_zero.mpr hh⟩⟩⟩)
    have nz (i) : x.val i ≠ 0 := fun e => he i i 0 (by simp [s]) (by simp [e])
    refine mem_filter.mpr ⟨mem_univ _, nz, fun i j h => ?_⟩
    by_contra ne'
    refine he i j (x.val i / x.val j) ?_ (div_mul_cancel₀ _ (nz j)).symm
    unfold s
    rw [ite_eq_right ne', mem_nthRootsFinset hd, div_pow,
      div_eq_div_iff (pow_ne_zero _ (nz j)) (ha i), mul_comm]
    exact h
  apply (many ρ).trans
  have hl := card_le_card sub
  rw [card_compl] at hl
  change Fintype.card ↥V ≤ _
  omega

omit [Fintype K] in
lemma basepoint (hd : 0 < d) (c : K) :
    ∃ x, Desc ρ x ∧ ∏ i, x i = algebraMap K L c := by
  obtain ⟨b,hb⟩ := FiniteField.norm_surjective K L c
  let i₀ : Fin d := ⟨0,hd⟩
  let y (i) := if i = i₀ then b else 1
  refine ⟨fun i => ∏ g, move ρ g y i, fun g i => ?_, ?_⟩
  · rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun j => (move_mul ..).symm)
  · rw [prod_comm, ← hb, Algebra.norm_eq_prod_automorphisms]
    refine prod_congr rfl (fun g _ => ?_)
    unfold move
    rw [← map_prod, Equiv.prod_comp, prod_ite_eq', ite_eq_left (mem_univ _)]

variable (F : Family) (π : Gal(L/K) →* Perm (Fin F.d))

omit [Fintype K] in
lemma realize (b : K) (hm : F.monic = true → b = 1)
    (r) (hr : Desc π r)
    (hc : F.c ≠ 0 → ∏ i, r i = (-1)^F.d * (F.c:L)) :
    ∃ x, (F.poly x).coeff F.d = b ∧ ∀ i, aeval (r i) (F.poly x) = 0 := by
  let f := ∏ i, (X - C (r i))
  obtain ⟨g,hg⟩ : f ∈ lifts (algebraMap K L) := by
    refine (lifts_iff_coeff_lifts f).mpr fun i =>
      (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => ?_
    have e : f.map (σ : L →+* L) = f := by
      unfold f; rw [Polynomial.map_prod]
      exact Fintype.prod_equiv (π σ) _ _ fun j => by simp [hr σ j]
    exact (coeff_map ..).symm.trans (congrArg (fun z => z.coeff i) e)
  have hg' : g.map (algebraMap K L) = f := hg
  have hd : f.natDegree = F.d := by simp [f]
  have hl : f.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have cg : g.coeff F.d = 1 := by
    apply (algebraMap K L).injective
    rw [← coeff_map, hg', map_one, ← hd]
    exact hl
  have cb : (b • g).coeff F.d = b := by simp [cg]
  have sh : F.Shape 1 (b • g) := by
    refine ⟨(natDegree_smul_le _ _).trans ?_, fun h => cb.trans (hm h), fun h => ?_⟩
    · rw [← natDegree_map_eq_of_injective (algebraMap K L).injective _, hg', hd]
    rw [hm (F.fixed h).1, one_smul, one_mul]
    apply (algebraMap K L).injective
    rw [← coeff_map, hg', map_intCast]
    change constantCoeff f = _
    unfold f
    rw [map_prod]
    have row (i) : constantCoeff (X - C (r i)) = -1 * r i := by simp
    simp_rw [row, prod_mul_distrib, hc h, prod_const, card_univ,
      Fintype.card_fin, ← mul_assoc, ← mul_pow]
    simp
  use F.free (b • g)
  rw [sh.poly_free]
  refine ⟨cb, fun i => ?_⟩
  rw [map_smul, aeval_def, ← eval_map, hg']
  have hz : f.eval (r i) = 0 := by
    unfold f; rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  rw [hz, smul_zero]

def cand (d : ℕ) (a b : L) (f : K[X]) :=
  (f.map (algebraMap K L)).roots.toFinset.biUnion fun y => nthRootsFinset d (y*b/a)

omit [Fintype K] [Fintype L] in
lemma cand_bound (a b : L) (x) :
    #(cand F.d a b (F.poly (R := K) x)) ≤ F.d * F.d := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun _ _ => roots_bound ..)).trans
    (Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (natDegree_map_le.trans (F.shape_poly x).degree)))))

omit [Fintype K] [Fintype L] in
lemma cand_mem (f : K[X]) (hf : f ≠ 0) (a b z : L) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : aeval (a * z^F.d / b) f = 0) :
    z ∈ cand F.d a b f := by
  rw [aeval_def, ← eval_map] at h
  refine mem_biUnion.mpr ⟨_, Multiset.mem_toFinset.mpr
    ((mem_roots (Polynomial.map_ne_zero hf)).mpr h), ?_⟩
  rw [mem_nthRootsFinset F.dpos, div_mul_cancel₀ _ hb, mul_div_cancel_left₀ _ ha]

lemma count (lc den : Finset K) (s : Finset (Fin F.n → K))
    (hq : 2 * F.d^3 ≤ Fintype.card K)
    (hc : F.c ≠ 0 → (F.c : K) ≠ 0)
    (hl : ∀ b ∈ lc, b ≠ 0 ∧ (F.monic = true → b = 1))
    (hd0 : 1 ∈ den) (hd : F.c ≠ 0 → den = univ)
    (hs : ∀ x, (F.poly x).coeff F.d ≠ 0 →
      ∀ r, Desc π r → Function.Injective r → (∀ i, aeval (r i) (F.poly x) = 0) → x ∈ s) :
    #lc * Fintype.card K ^ F.d ≤ 2 * (#s * #den * (F.d * F.d)^F.d) := by
  let c : K := if F.c = 0 then 1 else (-1)^F.d * F.c
  have cnz : c ≠ 0 := by unfold c; split; exact one_ne_zero; exact mul_ne_zero (by simp) (hc ‹_›)
  obtain ⟨a,ha,prod⟩ := basepoint π F.dpos c
  have nz (i) : a i ≠ 0 := prod_ne_zero_iff.mp
      (show (∏ j, a j) ≠ 0 by rw [prod]; exact (_root_.map_ne_zero _).mpr cnz) i (mem_univ _)
  let P (v : (Fin F.n → K) × K) : Finset (K × (Fin F.d → L)) :=
    {(F.poly v.1).coeff F.d} ×ˢ
      Fintype.piFinset fun i => cand F.d (a i) (algebraMap K L v.2) (F.poly v.1)
  have small (v) : #(P v) ≤ (F.d * F.d)^F.d := by
    unfold P
    rw [card_product, card_singleton, one_mul, Fintype.card_piFinset]
    exact (prod_le_prod (fun _ _ => cand_bound ..)).trans (by simp)
  apply (Nat.mul_le_mul_left _ (good_card π hq F.dpos a nz)).trans
  rw [mul_left_comm, ← card_product, ← card_product]
  apply Nat.mul_le_mul_left
  apply le_trans _ (show #((s ×ˢ den).biUnion P) ≤ _ from
    card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun v _ => small v)))
  refine card_le_card_of_injOn (fun z => (z.1,z.2.val)) ?_
    (Function.Injective.injOn (Function.injective_id.prodMap Subtype.val_injective))
  rintro ⟨b,z⟩ h
  obtain ⟨hb,hz⟩ := mem_product.mp h
  obtain ⟨-,znz,zinj⟩ := mem_filter.mp hz
  obtain ⟨e,he,enz,heq⟩ : ∃ e ∈ den, algebraMap K L e ≠ 0 ∧
      (F.c ≠ 0 → algebraMap K L e = ∏ i, z.val i) := by
    by_cases h0 : F.c = 0
    · exact ⟨1,hd0,by simp,by simp [h0]⟩
    rw [hd h0]
    obtain ⟨e,he⟩ : (∏ i, z.val i) ∈ Set.range (algebraMap K L) := by
      refine (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun g => ?_
      rw [map_prod]
      exact Fintype.prod_equiv (π g) _ _ (fun i => z.property g i)
    exact ⟨e, mem_univ _, by rw [he]; exact prod_ne_zero_iff.mpr (fun i _ => znz i),
      fun _ => he⟩
  let r i := a i * (z.val i)^F.d / algebraMap K L e
  have dr : Desc π r := by
    intro g i
    unfold r
    rw [map_div₀, map_mul, map_pow, ha, z.property g i, g.commutes]
  obtain ⟨x,xlc,xr⟩ := realize F π b (hl b hb).2 r dr (by
    intro h0
    unfold r
    rw [prod_div_distrib, prod_mul_distrib, prod, prod_const, card_univ, Fintype.card_fin,
      prod_pow, ← heq h0, mul_div_cancel_right₀ _ (pow_ne_zero _ enz)]
    simp [c,h0])
  have xnz : (F.poly x).coeff F.d ≠ 0 := xlc.symm ▸ (hl b hb).1
  refine mem_biUnion.mpr ⟨(x,e), mem_product.mpr ⟨hs x xnz r dr
    (fun _ _ g => zinj ((div_left_inj' enz).mp g)) xr,he⟩, ?_⟩
  refine mem_product.mpr ⟨mem_singleton.mpr xlc.symm, Fintype.mem_piFinset.mpr fun i =>
    cand_mem F _ (fun h => xnz (by rw [h,coeff_zero])) _ _ _ (nz _) enz (xr i)⟩

lemma count' (s : Finset (Fin F.n → K)) (hq : 2 * F.d^3 ≤ Fintype.card K)
    (hc : F.c ≠ 0 → (F.c : K) ≠ 0)
    (hs : ∀ x, (F.poly x).coeff F.d ≠ 0 →
      ∀ r, Desc π r → Function.Injective r → (∀ i, aeval (r i) (F.poly x) = 0) → x ∈ s) :
    Fintype.card K ^ F.n ≤ 4 * (#s * (F.d * F.d)^F.d) := by
  cases hm : F.monic
  · have h := count F π (univ.erase 0) {1} s hq hc (by simp [hm]) (by simp)
      (by simp [F.c_zero hm]) hs
    rw [card_singleton, mul_one] at h
    have hsize : Fintype.card K ≤ 2 * #(univ.erase (0:K)) := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
      have : 1 < Fintype.card K := Fintype.one_lt_card
      omega
    conv_lhs => rw [F.n_primitive hm, pow_succ']
    exact (Nat.mul_le_mul_right _ hsize).trans (by rw [mul_assoc]; omega)
  · apply le_trans _ (show 2 * (#s * (F.d * F.d)^F.d) ≤ _ from Nat.mul_le_mul_right _ (by decide))
    by_cases hz : F.c = 0
    · conv_lhs => rw [F.n_monicFree hm hz]
      simpa using count F π {1} {1} s hq hc (by simp) (by simp) (by simp [hz]) hs
    have h := count F π {1} univ s hq hc (by simp) (by simp) (by simp) hs
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := K))
    rw [card_singleton, one_mul, card_univ, mul_right_comm _ (Fintype.card K), ← mul_assoc] at h
    conv_lhs => rw [F.n_prescribed hz, ← pow_succ, Nat.sub_add_cancel F.dpos]
    exact h

open FiniteField

variable (σ : Perm (Fin F.d)) (q : Nat.Primes)

@[expose] public def threshold (F : Family) := max (2 * F.d^3) F.c.natAbs
@[expose] public def factor (F : Family) := 4 * (F.d * F.d)^F.d

public lemma factor_pos : 0 < factor F := by unfold factor; have := F.dpos; positivity

public lemma mem_hits (x) : x ∈ hits F σ q ↔ Test F σ q x := by simp [hits]

public lemma many_hits (hq : threshold F < q.val) :
    q.val ^ F.n ≤ factor F * #(hits F σ q) := by
  let k := ZMod q.val
  let B := GaloisField q.val (orderOf σ)
  let := Fintype.ofFinite B
  let f := frobeniusAlgEquivOfAlgebraic k B
  have gen (g) : g ∈ Subgroup.zpowers f := by
    obtain ⟨j,rfl⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow k B).2 g
    exact ⟨j.val, zpow_natCast ..⟩
  have ord : orderOf σ ∣ orderOf f := by
    rw [orderOf_frobeniusAlgEquivOfAlgebraic, GaloisField.finrank _ (orderOf_pos _).ne']
  let p := monoidHomOfForallMemZpowers gen ord
  have pf : p f = σ := by simp [p]
  obtain ⟨hq,hc⟩ := max_lt_iff.mp hq
  have card : Fintype.card k = q.val := ZMod.card _
  conv_lhs => rw [← card]
  rw [factor, mul_right_comm, mul_assoc]
  refine count' F p _ (card.symm ▸ hq.le) (fun nz e => hc.not_ge ?_) ?_
  · exact Nat.le_of_dvd (Int.natAbs_pos.mpr nz)
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e))
  · intro x hnz r hr hi hx
    refine (mem_hits ..).mpr ⟨hnz, B, inferInstance, inferInstance,
      inferInstance, r, hi, hx, fun i => ?_⟩
    have e : (r i) ^ Fintype.card k = r (p f i) := hr f i
    rwa [card,pf] at e

end OAI.NumberTheory.Transcendence.CurvePeriods.Count.Frobenius
