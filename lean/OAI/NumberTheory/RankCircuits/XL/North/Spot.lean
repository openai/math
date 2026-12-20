module
public import OAI.NumberTheory.RankCircuits.XL.North.Neck
import OAI.NumberTheory.RankCircuits.XL.Seed.DNorm
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Finite place bridge

`Neck` labels embeddings in QB by a finite place at p: take
the kernel of reduction after embedding to QL(p). There we show
the norm rule using the divisor at that place.

Here we complete the interface needed by Seed, with
`bridge : Seed.NFBridge`.

Counting: to count the embeddings with given label w, find a
principal divisor equal at all places above p to w. Field norm has
p-adic valuation f(w) on it. But each embedding with label w
contributes 1/e(w) and the others zero; hence the count is e(w) f(w).

For the orbit description, the inertia orbit has size at least
e by our inertia bound applied to a uniformizer. Residue action
shows that its first f Frobenius shifts are disjoint. But all these
still have the same place label. The count forces equality.

Approximation in the fixed field of the embedding stabilizer
is immediate via topological closure (contains ℚp) and Galois theory.
-/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Neck
open Function Filter Topology

variable (p : Nat.Primes)
open Seed NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

private lemma tail_unit {I : D K} (h : ∀ v ∈ above K p, I v = 0) :
    ‖(I.norm : QL p)‖ = 1 := by
  refine D.span_ind (motive := fun J => ‖(J.norm : QL p)‖ = 1) I (by simp) ?_ ?_ ?_
  · intro J L hj hl
    rw [D.norm_add, Rat.cast_mul, norm_mul, hj, hl, mul_one]
  · intro J hj
    rw [D.norm_neg, Rat.cast_inv, norm_inv, hj, inv_one]
  · intro v hv
    have ne : ¬ (p : ℕ) ∣ (v.p : ℕ) := by
      intro d
      have : p = v.p := Subtype.ext (((Nat.dvd_prime v.p.2).mp d).resolve_left p.2.ne_one)
      exact (Finsupp.mem_support_iff.mp hv) (h v (mem_above.mpr this.symm))
    rw [D.norm_atom, Rat.cast_natCast, v.q_eq, Nat.cast_pow, norm_pow, norm_nat_unit p ne, one_pow]

private lemma norm_product (x : Kˣ) :
    ‖((divisor (x : K)).norm : QL p)‖ = ∏ a : Emb K, ‖here p a x‖ := by
  rw [D.norm_divisor]
  have abs' (q : ℚ) : ‖((|q| : ℚ) : QL p)‖ = ‖(q : QL p)‖ := by
    rcases abs_choice q with h|h <;> simp [h]

  rw [abs', ← map_ratCast (via p)]
  change ‖via p (algebraMap ℚ QB (Algebra.norm ℚ (x : K)))‖ = _
  rw [Algebra.norm_eq_prod_embeddings, map_prod, norm_prod]
  exact (Fintype.prod_equiv Emb.alg _ _ (fun _ => rfl)).symm

theorem count (v : V K) (hv : v.p = p) :
    Set.ncard {a : Emb K | label p a = v} = v.e * v.f := by
  obtain ⟨x,_,hx⟩ := hit v.atom (above K p)
  have t := tail_unit p (I := divisor (x : K) - v.atom)
    (fun w hw => sub_eq_zero.mpr (hx w hw))
  rw [D.norm_sub, D.norm_atom, Rat.cast_div, Rat.cast_natCast,
    v.q_eq, hv, Nat.cast_pow, norm_div, norm_pow,
    div_eq_one_iff_eq (pow_ne_zero _ (norm_p_pos p).ne'), norm_product] at t
  have h (a : Emb K) : ‖here p a (x : K)‖ ^ v.e =
      if label p a = v then ‖((p : ℕ) : QL p)‖ else 1 := by
    have val : (label p a).ord x = _ := hx _ (mem_above.mpr (prime_label p a))
    split
    · rename_i eq
      subst v
      rw [norm_pow_p p a x.ne_zero, val, V.atom_apply, ite_eq_left rfl, zpow_one]
    · rename_i ne
      rw [unit p a x.ne_zero (by rw [val, V.atom_apply, ite_eq_right (Ne.symm ne)]), one_pow]
  have u := congrArg (· ^ v.e) t
  rw [← Finset.prod_pow] at u
  simp only [h, ← Finset.prod_filter, Finset.prod_const, ← pow_mul] at u
  have : {a : Emb K | label p a = v} = (↑(Finset.univ.filter fun a => label p a = v) : Set (Emb K)) := by
    ext; simp
  rw [this, Set.ncard_coe_finset, mul_comm]
  exact (pow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)).injective u

lemma count_spot (a : Emb K) :
    (Set.range (spot p a)).ncard = (p : ℕ) ^ (label p a).f := by
  rw [← Nat.card_coe_set_eq]
  calc
    _ = Nat.card (𝓞 K ⧸ RingHom.ker (spot p a)) :=
      (Nat.card_congr (RingHom.quotientKerEquivRange _).toEquiv).symm
    _ = (label p a).q := by rw [V.q, label_ideal]; rfl
    _ = _ := by rw [V.q_eq, prime_label]

open Polynomial

lemma spot_exponent (a : Emb K) {i j : ℕ} (hi : i < (label p a).f) (hj : j < (label p a).f)
    (h : ∀ z, spot p a z ^ (p : ℕ)^i = spot p a z ^ (p : ℕ)^j) :
    i = j := by
  by_contra ne
  have lt := pow_right_strictMono₀ p.2.one_lt
  let P : Polynomial (kL p) := X ^ (p : ℕ)^i - X ^ (p : ℕ)^j
  have pn : P ≠ 0 := fun he => ne (lt.injective (by
      have := congrArg natDegree (sub_eq_zero.mp he)
      simpa using this))
  have le : (Set.range (spot p a)).ncard ≤ P.natDegree := by
    have : Set.range (spot p a) ⊆ (P.roots.toFinset : Set (kL p)) := by
      rintro _ ⟨z,rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots pn]
      simp [IsRoot.def, P, h]
    refine (Set.ncard_le_ncard this).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (card_roots' P)

  rw [count_spot] at le
  apply le.not_gt
  refine (natDegree_sub_le ..).trans_lt ?_
  rw [natDegree_X_pow, natDegree_X_pow]
  exact max_lt (lt hi) (lt hj)

private abbrev ringlet (a : Emb K) := {b | ∃ g ∈ inertia p, loc p g • a = b}

private lemma ringlet_card (a : Emb K) : (label p a).e ≤ (ringlet p a).ncard := by
  obtain ⟨x,hx,hv⟩ := V.exists_at (label p a) 1
  refine (orbit_lower (p := p) (x := here p a x) ?_).trans ?_
  · have : (label p a).ord x = 1 := hv
    rw [norm_pow_p p _ hx, this, zpow_one]
  · have sub : Set.range (fun g : inertia p => (g : GLoc p) (here p a x)) ⊆
        (fun b => here p b x) '' ringlet p a := by
      rintro _ ⟨g,rfl⟩
      exact ⟨_, ⟨g,g.2,rfl⟩, here_smul p a g x⟩
    exact (Set.ncard_le_ncard sub ((ringlet p a).toFinite.image _)).trans Set.ncard_image_le

private lemma wraps (a : Emb K) :
    (ringlet p a).ncard = (label p a).e ∧
    ∀ b, label p a = label p b → ∃ g, loc p g • a = b := by
  obtain ⟨φ,hφ⟩ := exists_froben p
  let d := (label p a).f
  let f (t : ringlet p a × Fin d) := loc p (φ ^ t.2.val) • t.1.val
  have act (t) (x : 𝓞 K) : spot p (f t) x = spot p a x ^ (p : ℕ)^t.2.val := by
    rcases t with ⟨⟨_,g,hg,rfl⟩,i⟩
    change spot p (loc p (φ ^ i.val) • (loc p g • a)) x = _
    rw [spot_smul, spot_smul, (air_eq_one p).mpr hg, map_pow, (air_eq_drift p).mpr hφ, drift_pow]
    rfl
  have inj : Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have : i.val = j.val := spot_exponent p a i.isLt j.isLt fun x =>
      (act (b,i) x).symm.trans (h.symm ▸ act (c,j) x)
    obtain rfl := Fin.ext this
    exact Prod.ext (Subtype.ext (smul_left_cancel _ h)) rfl
  have reached (t) : ∃ g, loc p g • a = f t := by
    obtain ⟨g,_,h⟩ := t.1.2
    exact ⟨φ ^ t.2.val * g, by rw [map_mul, mul_smul, h]⟩

  have c : (Set.range f).ncard = (ringlet p a).ncard * d := by
    rw [Set.ncard_range_of_injective inj, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_fin]
  have all : Set.range f = {b | label p b = label p a} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨t,rfl⟩
      obtain ⟨g,h⟩ := reached t
      exact Set.mem_ofPred.mpr (by rw [← h, label_smul])
    · rw [count p _ (prime_label p a), c]
      exact Nat.mul_le_mul_right _ (ringlet_card p a)
  constructor
  · rw [all, count p _ (prime_label p a)] at c
    exact Nat.eq_of_mul_eq_mul_right (label p a).f_pos c.symm
  intro b h
  obtain ⟨t,rfl⟩ := show b ∈ Set.range f by rw [all]; exact h.symm
  exact reached t

theorem places : IsPlaceMap p (label (K := K) p) where
  prime := prime_label p
  norm_pow a x hx := by
    change ‖here p a x‖ ^ _ = _
    rw [norm_pow_p p a hx, norm_p, inv_zpow, zpow_neg]
  fiber a b := ⟨(wraps p a).2 b, by rintro ⟨g,rfl⟩; rw [label_smul]⟩
  count := count p
  inertia_count a := (wraps p a).1

theorem bridge : NFBridge where
  places _ _ _ p := ⟨_, places p⟩
  approx {K} _ _ p a y h ε he := by
    let S := Set.range (here p a)
    have base (x : ℚ_[p]) : algebraMap ℚ_[p] (QL p) x ∈ closure S := by
      refine (Padic.denseRange_ratCast p).induction_on x
        (isClosed_closure.preimage (continuous_algebraMap ℚ_[p] (QL p))) ?_
      exact fun q => subset_closure ⟨q, by simp⟩
    let F : IntermediateField ℚ_[p] (QL p) :=
      (here p a).fieldRange.topologicalClosure.toIntermediateField base
    have hy : y ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
      intro g hg
      refine h g (Emb.ext fun x => (via p).injective ?_)
      change here p (loc p g • a) x = here p a x
      rw [here_smul]
      exact (IntermediateField.mem_fixingSubgroup_iff ..).mp hg _
        (subset_closure (s := S) ⟨x,rfl⟩)
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp (show y ∈ closure S from hy) ε he
    rw [dist_comm, dist_eq_norm] at hx
    exact ⟨x,hx⟩
