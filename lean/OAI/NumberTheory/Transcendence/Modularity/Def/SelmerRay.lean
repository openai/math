module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

public import OAI.NumberTheory.Transcendence.Modularity.Base
public import OAI.NumberTheory.Transcendence.Arith.Adele.RelIndex
public import OAI.NumberTheory.Transcendence.Arith.Place.Count
import OAI.NumberTheory.Transcendence.Arith.Place.Log


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.Selmer

open Arith Idele NumberField Subgroup

abbrev power (p : Nat.Primes) (X : Type*) [CommGroup X] : Subgroup X :=
  (powMonoidHom p.val).range

lemma pow_mem_power (p) {X : Type*} [CommGroup X] (x : X) : x^p.val ∈ power p X := ⟨x,rfl⟩

lemma power_ker_index (p : Nat.Primes) {X Y : Type*} [CommGroup X] [CommGroup Y]
    (f : X →* Y) (hf : Function.Surjective f) :
    (power p X ⊔ f.ker).index = (power p Y).index := by
  rw [← comap_map_eq, index_comap_of_surjective _ hf]
  congr 1
  ext
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(map_pow f x _).symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨_,pow_mem_power p x,map_pow f x _⟩

variable {p : Nat.Primes} {K : Type*} [Field K] [NumberField K]

lemma valuation_index (p) (v : FinPlace K) :
    (power p _ ⊔ v.place.subgroup).index = p.val := by
  rw [show v.place.subgroup = v.ordHom.ker from Subgroup.ext fun _ ↦ mem_subgroup_ord.symm,
    power_ker_index _ _ v.ord_surjective]
  exact nsmul_index_int _

def Split (p q : Nat.Primes) : Prop :=
  q ≠ p ∧ ∃ x : ℚ_[q], IsPrimitiveRoot x p.val

lemma unit_index (v : FinPlace K) (hv : Split p v.resPrime) :
    (power p _).relIndex v.place.subgroup = p.val := by
  obtain ⟨hne,x,hx⟩ := hv
  have hd : ¬v.resPrime.val ∣ p.val :=
    fun h => hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.resPrime.prop p.prop).mp h))
  have hc : Nat.card (rootsOfUnity p.val v.place.Completion) = p.val :=
    let w : PPlace K v.resPrime := ⟨v,rfl⟩
    show Nat.card (rootsOfUnity p.val w.place.Completion) = p.val from
    (hx.map_of_injective (algebraMap ℚ_[v.resPrime] w.place.Completion).injective).card_rootsOfUnity
  have h := relIndex_mul_index (show power p _ ≤ power p _ ⊔ v.place.subgroup from le_sup_left)
  rw [valuation_index, relIndex_sup_left, power, v.index_pow_range p.prop.ne_zero,
    padicValNat.eq_zero_of_not_dvd hd, pow_zero, one_pow, mul_one, hc] at h
  exact mul_right_cancel₀ p.prop.ne_zero h

/-- Number of finite places above S. -/
def nP (K : Type*) [Field K] [NumberField K] (S : Finset Nat.Primes) : ℕ :=
  ∑ q ∈ S, Nat.card (PPlace K q.val)

structure Window (p : Nat.Primes) (K : Type*) [Field K] [NumberField K] where
  S : Finset Nat.Primes
  Q : Finset Nat.Primes
  T : Finset Nat.Primes
  sub : S ⊆ T
  disj : Disjoint Q T
  split (q) : q ∈ Q → Split p q
  clears : Clears K T
  imaginary (hp : p.val = 2) : IsTotallyComplex K

namespace Window

variable (W : Window p K)

lemma notQ {q} (h : q ∈ W.T) : q ∉ W.Q := Finset.disjoint_right.mp W.disj h
lemma notT {q} (h : q ∈ W.Q) : q ∉ W.T := Finset.disjoint_left.mp W.disj h

def boundary (v : Place K) : Subgroup v.Completionˣ :=
  match v with
  | .inf _ => ⊤
  | .fin w =>
    if w.resPrime ∈ W.Q then power p _
    else if w.resPrime ∈ W.S then ⊤
    else power p _ ⊔ w.place.subgroup

def signal : Subgroup (Idele K) := box W.boundary

def ray : Subgroup (Idele K) :=
  W.signal ⊓ restricted K W.T ⊔ diag.range

def constraint : Subgroup (SUnits K W.T) :=
  W.signal.comap (diag.comp (SUnits K W.T).subtype)

lemma power_le (v) : power p _ ≤ W.boundary v := by
  cases v
  · exact le_top
  · rw [boundary]; split; exact le_rfl; split; exact le_top; exact le_sup_left

lemma pow_mem (x : Idele K) : x^p.val ∈ W.signal :=
  fun v ↦ by rw [Idele.pow_apply]; exact W.power_le v (pow_mem_power ..)

lemma pow_constraint (x : SUnits K W.T) : x^p.val ∈ W.constraint := by
  rw [constraint, mem_comap, map_pow]
  exact W.pow_mem _

lemma boundary_S (v : FinPlace K) (h : v.resPrime ∈ W.S) :
    W.boundary (.fin v) = ⊤ := by
  rw [boundary, ite_eq_right (W.notQ (W.sub h)), ite_eq_left h]

lemma boundary_Q (v : FinPlace K) (h : v.resPrime ∈ W.Q) :
    W.boundary (.fin v) = power p _ := ite_eq_left h

lemma subgroup_le (v : FinPlace K) (h : v.resPrime ∉ W.Q) :
    v.place.subgroup ≤ W.boundary (.fin v) := by
  rw [boundary, ite_eq_right h]
  split
  · exact le_top
  · exact le_sup_right

lemma pow_ray (x : Idele K) : x^p.val ∈ W.ray := by
  obtain ⟨y,hy,z,rfl⟩ := W.clears.factor x
  rw [mul_pow, ← map_pow]
  exact mem_sup.mpr ⟨_, ⟨W.pow_mem _,(restricted ..).pow_mem hy _⟩, _, ⟨_,rfl⟩, rfl⟩

lemma ray_single_unit (v : FinPlace K) (h : v.resPrime ∉ W.Q)
    (x) (hx : x ∈ v.place.subgroup) :
    Idele.single (.fin v) x ∈ W.ray :=
  mem_sup_left ⟨single_mem_box.mpr (W.subgroup_le v h hx), (single_mem_level x).mpr fun _ ↦ hx⟩

lemma ray_single_S (v : FinPlace K) (h : v.resPrime ∈ W.S) (x) :
    Idele.single (.fin v) x ∈ W.ray := by
  refine mem_sup_left ⟨single_mem_box.mpr ?_,
    (single_mem_level x).mpr fun hv ↦ (hv (W.sub h)).elim⟩
  rw [W.boundary_S v h]
  trivial

lemma ray_open : IsOpen (W.ray : Set (Idele K)) := by
  refine Subgroup.isOpen_mono le_sup_left ((isOpen_box ?_ ?_).inter (isOpen_level _))
  · rintro (_ | v)
    · exact isOpen_univ
    · exact Subgroup.isOpen_mono (W.power_le _) (v.isOpen_pow_range p.prop.ne_zero)
  · refine (places_finite W.Q.finite_toSet).eventually_cofinite_notMem.mono ?_
    rintro (_|v) h
    · exact le_top
    · exact W.subgroup_le v h

lemma count :
    W.constraint.index * W.ray.index = p.val ^ (nP K (W.T \ W.S) + nP K W.Q) := by
  classical
  rw [constraint, ray, W.clears.rayIndex]
  let S := (W.T \ W.S) ∪ W.Q
  let B := finitePlaces K S
  let := (finitePlaces_finite (K := K) S.finite_toSet).fintype
  have hc : Fintype.card B = nP K (W.T \ W.S) + nP K W.Q := by
    rw [← Nat.card_eq_fintype_card, show B = finitePlaces K S from rfl, card_finitePlaces]
    exact Finset.sum_union ((W.disj.symm).mono_left Finset.sdiff_subset)
  rw [signal, restricted, level, relIndex_box _ _ B, ← hc,
    ← Finset.card_univ, ← Finset.prod_const]
  · refine Finset.prod_congr rfl ?_
    rintro ⟨_|v,h⟩ -
    · exact False.elim h
    · rcases Finset.mem_union.mp ((fin_mem_finitePlaces v).mp h) with hv|hv
      · obtain ⟨ht,hs⟩ := Finset.mem_sdiff.mp hv
        rw [boundary, ite_eq_right (W.notQ ht), ite_eq_right hs,
          ite_eq_left ((fin_mem_places v).mpr ht), relIndex_top_right, valuation_index]
      · rw [W.boundary_Q v hv, ite_eq_right (mt (fin_mem_places v).mp (W.notT hv))]
        exact unit_index v (W.split _ hv)
  · rintro (_|v) hv
    · exact le_top
    · have : v.resPrime ∉ S := hv
      split
      · next ht =>
        rw [W.boundary_S v (by_contra fun hs =>
          this (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht,hs⟩)))]
      · exact W.subgroup_le v (fun h => this (Finset.mem_union_right _ h))

lemma ray_index_ne : W.ray.index ≠ 0 :=
  right_ne_zero_of_mul (W.count.symm ▸ pow_ne_zero _ p.prop.ne_zero)

end Window

end OAI.NumberTheory.Transcendence.Modularity.Def.Selmer
