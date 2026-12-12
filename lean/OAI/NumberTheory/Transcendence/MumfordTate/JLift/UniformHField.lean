module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformHSpec
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate

/-!
# Preliminaries on fields of one variable and values
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

open Polynomial

variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation Ω Γ} {K L : Subfield Ω}

def extFld (h : K ≤ L) : IntermediateField K Ω :=
  { L with algebraMap_mem' := fun x => h x.property }

open IntermediateField

lemma adjoin_eq (K : Subfield Ω) (s : Set Ω) :
    (adjoin K s).toSubfield = K ⊔ Subfield.closure s := by
  rw [adjoin_toSubfield, show Set.range (algebraMap K Ω) = K from Subtype.range_val]
  rw [Subfield.closure_union, Subfield.closure_eq]

lemma adj_eq (K : Subfield Ω) (x : Ω) :
    adj K x = K⟮x⟯.toSubfield := (adjoin_eq K _).symm

lemma adj_le {x : Ω} (h : K ≤ L) (hx : x ∈ L) : adj K x ≤ L :=
  sup_le h (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr hx))

lemma le_adj {x : Ω} : K ≤ adj K x := le_sup_left

lemma mem_adj (K : Subfield Ω) (x : Ω) : x ∈ adj K x := by
  rw [adj_eq]
  exact mem_adjoin_simple_self K x

def acl (K : Subfield Ω) := (algebraicClosure K Ω).toSubfield

lemma mem_acl {x : Ω} : x ∈ acl K ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff

lemma le_acl : K ≤ acl K := fun x hx => (algebraicClosure K Ω).algebraMap_mem ⟨x,hx⟩
lemma acl_mono (h : K ≤ L) : acl K ≤ acl L := by
  intro x hx
  exact mem_acl.mpr ((mem_acl.mp hx).tower_top (extFld h))

instance [IsAlgClosed Ω] : IsAlgClosed (acl K) :=
  show IsAlgClosed (algebraicClosure K Ω) from IsAlgClosure.isAlgClosed K

lemma acl_eq (K : Subfield Ω) [IsAlgClosed K] : acl K = K := by
  apply le_antisymm _ le_acl
  intro x hx
  change x ∈ algebraicClosure K Ω at hx
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K Ω)] at hx
  obtain ⟨y, rfl⟩ := hx
  exact y.property

lemma transc [IsAlgClosed K] {x : Ω} (hx : x ∉ K) : Transcendental K x :=
  fun h => hx ((acl_eq K) ▸ mem_acl.mpr h)

lemma exchange [IsAlgClosed K] [IsAlgClosed Ω] {x y : Ω}
    (hx : x ∉ K) (hy : y ∉ K) (h : y ∈ acl (adj K x)) :
    acl (adj K x) ≤ acl (adj K y) := by
  suffices adj K x ≤ acl (adj K y) from
    (acl_mono this).trans (acl_eq _).le
  refine adj_le (le_adj.trans le_acl) ?_
  rw [adj_eq, mem_acl] at h ⊢
  exact isAlgebraic_adjoin_iff.mpr
    (IsAlgebraic.adjoin_singleton (transc hx) (transc hy) (isAlgebraic_adjoin_iff.mp h))

structure Curve (K L : Subfield Ω) : Prop where
  sub : K ≤ L
  exists_x : ∃ x ∈ L, x ∉ K
  fd (x : Ω) (hx : x ∈ L) (hy : x ∉ K) :
    FiniteDimensional (adj K x) (extFld (adj_le sub hx))

lemma exists_curve [IsAlgClosed K] [IsAlgClosed Ω] {w : Ω} (hw : w ∉ K)
    {s : Set Ω} (hs : s.Finite) (hs' : s ⊆ acl (adj K w)) :
    ∃ L, Curve K L ∧ s ⊆ L ∧ L ≤ acl (adj K w) := by
  let t := insert w s
  have : Finite t := (hs.insert w).to_subtype
  let L := K ⊔ Subfield.closure t
  have hK : K ≤ L := le_sup_left
  have ht : t ⊆ L := Subfield.closure_le.mp le_sup_right
  have hs'' : t ⊆ acl (adj K w) :=
    Set.insert_subset (le_acl (mem_adj _ _)) hs'
  have hL : L ≤ acl (adj K w) :=
    sup_le (le_adj.trans le_acl) (Subfield.closure_le.mpr hs'')
  refine ⟨L, ⟨hK, ⟨w,ht (Set.mem_insert _ _),hw⟩, ?_⟩, (Set.subset_insert ..).trans ht, hL⟩
  intro x hx hy
  have e : extFld (adj_le hK hx) = adjoin (adj K x) t := by
    apply toSubfield_injective
    rw [adjoin_eq]
    exact le_antisymm (sup_le_sup_right le_adj _)
      (sup_le (adj_le hK hx) le_sup_right)
  rw [e]
  apply finiteDimensional_adjoin
  exact fun f hf => (mem_acl.mp (exchange hw hy (hL hx) (hs'' hf))).isIntegral

lemma Curve.finite (h : Curve K L) (x : extFld h.sub) (hx : x.val ∉ K) :
    FiniteDimensional K⟮x⟯ (extFld h.sub) := by
  let E := extFld h.sub
  let F := adj K (x:Ω)
  let G := K⟮x⟯
  have hF : F ≤ L := adj_le h.sub x.property
  let i : F →+* E := algebraMap F (extFld hF)
  have hi (a : F) : i a ∈ G := by
    have : a.val ∈ G.map E.val := by
      rw [show G = K⟮x⟯ from rfl, adjoin_map, Set.image_singleton]
      exact show a.val ∈ K⟮x.val⟯.toSubfield from adj_eq K x.val ▸ a.property
    obtain ⟨b,hb,e⟩ := this
    exact (show b = i a from Subtype.ext e) ▸ hb
  apply RingHom.finite_algebraMap.mp
  apply RingHom.Finite.of_comp_finite (f := i.codRestrict G hi)
  exact show (algebraMap F (extFld hF)).Finite from
    RingHom.finite_algebraMap.mpr (h.fd _ x.property hx)

lemma factor_adj [IsAlgClosed K] (x : Ω) (P : Ω → Prop)
    (c : ∀ a ∈ K, P a) (sub : ∀ a ∈ K, P (x - a))
    (mul : ∀ f g, P f → P g → P (f * g))
    (inv : ∀ f, P f → P f⁻¹) :
    ∀ f ∈ adj K x, P f := by
  have h (p : K[X]) : P (aeval x p) := by
    rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, aeval_C]
    refine mul _ _ (c _ p.leadingCoeff.property) ?_
    induction p.roots using Multiset.induction_on with
    | empty => simpa using c 1 (one_mem _)
    | cons a _ ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C]
      exact mul _ _ (sub _ a.property) ih
  rw [adj_eq]
  intro f hf
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff K f).mp hf
  rw [div_eq_mul_inv]
  exact mul _ _ (h p) (inv _ (h q))

def Value (v : Valuation Ω Γ) (K : Subfield Ω) (r : Γ) : Prop :=
  ∃ f ∈ K, v f = r

namespace Value

variable {r s : Γ}

lemma of_mem {f : Ω} (hf : f ∈ K) : Value v K (v f) := ⟨_,hf,rfl⟩

lemma mono (h : Value v K r) (hK : K ≤ L) : Value v L r :=
  h.imp fun _ => And.imp_left fun ha => hK ha

lemma zero : Value v K 0 := ⟨0,zero_mem _,map_zero _⟩

lemma one : Value v K 1 := ⟨1,one_mem _,map_one _⟩

lemma mul (h : Value v K r) (h' : Value v K s) : Value v K (r * s) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact ⟨_,mul_mem ha hb, map_mul _ _ _⟩

lemma inv (h : Value v K r) : Value v K r⁻¹ := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨_,K.inv_mem ha,v.map_inv _⟩

lemma pow (h : Value v K r) (n : ℕ) : Value v K (r ^ n) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨_,pow_mem ha n,map_pow _ _ _⟩

lemma zpow (h : Value v K r) (n : ℤ) : Value v K (r ^ n) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n => rw [zpow_negSucc]; exact (h.pow (n+1)).inv

lemma div (h : Value v K r) (h' : Value v K s) : Value v K (r / s) :=
  div_eq_mul_inv r s ▸ h.mul h'.inv

lemma root [IsAlgClosed K] {n : ℕ} (h : Value v K (r ^ n)) (hn : 0 < n) :
    Value v K r := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (⟨a,ha⟩:K) hn
  refine ⟨_,b.property,?_⟩
  apply (pow_left_inj₀ zero_le zero_le hn.ne').mp
  rw [← h, ← map_pow]
  exact congrArg v (congrArg Subtype.val hb)

private lemma tie (z : ℕ → Ω) (d : ℕ) (hd : z d ≠ 0)
    (hz : ∑ i ∈ Finset.range (d+1), z i = 0) :
    ∃ i j, i < j ∧ j ≤ d ∧ v (z i) = v (z j) ∧ v (z j) ≠ 0 := by
  have hd' : d ∈ Finset.range (d+1) := by simp
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image _ (fun i => v (z i)) ⟨d,hd'⟩
  have hj' : v (z j) ≠ 0 := ne_zero_of_lt ((pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hd)).trans_le
    (h d hd'))
  by_contra he
  apply hj'
  rw [← v.map_sum_eq_of_lt hj, hz, map_zero]
  intro i hi
  obtain ⟨hi,hne⟩ := Finset.mem_sdiff.mp hi
  refine (h i hi).lt_of_ne fun e => he ?_
  simp at hi hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,j,h,by omega,e,hj'⟩
  · exact ⟨j,i,h,by omega,e.symm,e.trans_ne hj'⟩
lemma of_poly (v : Valuation Ω Γ) {f : Ω} {p : K[X]} (hp : p ≠ 0)
    (he : aeval f p = 0) (d : ℕ) (hd : p.natDegree ≤ d) :
    Value v K (v f ^ d.factorial) := by
  by_cases hf : f = 0
  · subst f; rw [map_zero]; exact zero.pow _
  let z (i : ℕ) := (p.coeff i : Ω) * f ^ i
  have hn : z p.natDegree ≠ 0 :=
    mul_ne_zero (K.subtype_injective.ne (leadingCoeff_ne_zero.mpr hp)) (pow_ne_zero _ hf)
  rw [aeval_eq_sum_range] at he
  obtain ⟨i,j,hij,hj,e,ne⟩ := tie (v := v) z _ hn he
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (show 0 < j-i by omega) (show j-i ≤ d by omega)
  rw [hm, pow_mul]
  dsimp only [z] at e ne
  simp only [map_mul, map_pow] at e ne
  apply Value.pow
  convert (Value.of_mem (v := v) (p.coeff i).property).div (Value.of_mem (p.coeff j).property) using 1
  rw [pow_sub₀ _ ((map_ne_zero v).mpr hf) hij.le, ← div_eq_mul_inv,
    div_eq_div_iff (pow_ne_zero _ ((map_ne_zero v).mpr hf)) (left_ne_zero_of_mul ne), e, mul_comm]

lemma of_acl {f : Ω} (hf : f ∈ acl K) :
    ∃ n : ℕ, 0 < n ∧ Value v K (v f ^ n) := by
  obtain ⟨p,hp,he⟩ := mem_acl.mp hf
  exact ⟨_, Nat.factorial_pos _, of_poly v hp he _ le_rfl⟩
end Value

lemma Curve.value (h : Curve K L) (v : Valuation Ω Γ)
    {x : Ω} (hx : x ∈ L) (hx' : x ∉ K) :
    ∃ n : ℕ, 0 < n ∧ ∀ f ∈ L, Value v (adj K x) (v f ^ n) := by
  have := h.fd _ hx hx'
  let E := extFld (adj_le h.sub hx)
  refine ⟨_, Nat.factorial_pos (Module.finrank (adj K x) E), fun f hf => ?_⟩
  let a : E := ⟨f,hf⟩
  refine Value.of_poly v (minpoly.ne_zero (IsIntegral.of_finite (adj K x) a)) ?_ _
    (minpoly.natDegree_le a)
  change aeval (E.val a) _ = 0
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H
