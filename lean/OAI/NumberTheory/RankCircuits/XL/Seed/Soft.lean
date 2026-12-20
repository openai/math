module

public import Mathlib.Analysis.Normed.Ring.Ultra

public import OAI.NumberTheory.RankCircuits.XL.Seed.NFBridge
public import OAI.NumberTheory.RankCircuits.XL.Seed.Near

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North

variable {K L : Type} [Field K] [Field L]
variable {S : Finset Nat.Primes} {r t : ℝ}
variable {x y : K}

/-- Ball at all embeddings over S. -/
def Soft (S : Finset Nat.Primes) (r : ℝ) (x : K) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ∀ a : Emb K, ‖via p (a x)‖ ≤ r

def Calm (S : Finset Nat.Primes) (x : K) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ∀ a : Emb K, ‖via p (a x)‖ = 1

namespace Soft

lemma mono (h : Soft S r x) (le : r ≤ t) : Soft S t x :=
  fun _ p a ↦ (h p a).trans le

lemma restrict {T} (h : Soft S r x) (sub : T ⊆ S) : Soft T r x :=
  fun _ p ↦ h (sub p)

lemma map (h : Soft S r x) (f : K →+* L) : Soft S r (f x) :=
  fun _ p a ↦ h p (a.comp f)

lemma map_iff [NumberField K] [NumberField L] (f : K →+* L) :
    Soft S r (f x) ↔ Soft S r x :=
  ⟨fun h _ p a ↦ by obtain ⟨b,rfl⟩ := a.extend f; exact h p b, (·.map f)⟩

lemma zero (hr : 0 ≤ r) : Soft S r (0 : K) := fun _ _ _ ↦ by simp [hr]

lemma add (hx : Soft S r x) (hy : Soft S r y) : Soft S r (x+y) :=
  fun _ p a ↦ by
   rw [map_add,map_add]
   exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx p a) (hy p a))

lemma neg (hx : Soft S r x) : Soft S r (-x) :=
  fun _ p a ↦ by simpa using hx p a

lemma sub (hx : Soft S r x) (hy : Soft S r y) : Soft S r (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma sum {ι} {s : Finset ι} {f : ι → K} (hr : 0 ≤ r) (h : ∀ i ∈ s, Soft S r (f i)) :
    Soft S r (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Soft S r) (fun _ _ ↦ add) (zero hr) h

lemma mul (hx : Soft S r x) (hy : Soft S t y) : Soft S (r*t) (x*y) :=
  fun _ p a ↦ by
    rw [map_mul,map_mul,norm_mul]
    exact mul_le_mul (hx p a) (hy p a) (norm_nonneg _) ((norm_nonneg _).trans (hx p a))

lemma mul' (hx : Soft S r x) (hy : Soft S 1 y) : Soft S r (x*y) :=
  (hx.mul hy).mono (mul_one _).le

lemma nat (n : ℕ) : Soft S 1 (n : K) :=
  fun _ _ _ ↦ by rw [map_natCast,map_natCast]; exact IsUltrametricDist.norm_natCast_le_one ..

lemma cast [CharZero K] {x : ℚ} (h : Soft S r x) : Soft S r (x : K) :=
  h.map (Rat.castHom K)

lemma calm (h : Soft S r (x-1)) (hr : r < 1) : Calm S x :=
  fun q p a ↦ by
    have lt : ‖via q (a (x-1))‖ < ‖via q (a 1)‖ := by
      simpa using (h p a).trans_lt hr
    simpa using (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne).trans
      (max_eq_right lt.le)

lemma rat {x : ℚ} : Soft S r x ↔ ∀ p ∈ S, ‖(x : ℚ_[p.val])‖ ≤ r := by
  have eq (a : Emb ℚ) (p : Nat.Primes) : ‖via p (a x)‖ = ‖(x : ℚ_[p.val])‖ := by
    rw [← norm_algebraMap' (QL p) (x : ℚ_[p.val]), map_ratCast, ← map_ratCast (via p), ← map_ratCast a]
    simp
  exact ⟨fun h p hp ↦ by rw [← eq (Classical.ofNonempty)]; exact h hp _,
    fun h p hp a ↦ by rw [eq]; exact h p hp⟩

variable [NumberField K]

lemma trace (hx : Soft S r x) (hr : 0 ≤ r) : Soft S r (Algebra.trace ℚ K x) := by
  intro p hp a
  have lift : Soft S r ((algebraMap ℚ QB) (Algebra.trace ℚ K x)) := by
    rw [trace_eq_sum_embeddings]
    exact sum hr (fun i _ ↦ hx.map i.toRingHom)
  rw [show a = (algebraMap ℚ QB : Emb ℚ) from Subsingleton.elim (α := ℚ →+* QB) ..]
  exact lift hp (RingHom.id _)

lemma bound (S : Finset Nat.Primes) {ι : Type*} [Finite ι] (x : ι → K) :
    ∃ c > 0, ∀ i, Soft S c (x i) := by
  obtain ⟨c,b⟩ := Set.finite_range (fun t : ι × S × Emb K ↦
    ‖via t.2.1 (t.2.2 (x t.1))‖) |>.bddAbove
  exact ⟨max c 1, by positivity, fun i p hp a ↦ (b ⟨(i,⟨p,hp⟩,a),rfl⟩).trans (le_max_left ..)⟩

lemma shrink (S : Finset Nat.Primes) {c} (hc : 0 < c) {ι : Type*} [Finite ι] (x : ι → K) :
    ∃ d > 0, ∀ {y}, Soft S d y → ∀ i, Soft S c (y * x i) := by
  obtain ⟨b,hb,h⟩ := bound S x
  exact ⟨_,div_pos hc hb, fun hy i ↦ (hy.mul (h i)).mono (div_mul_cancel₀ _ hb.ne').le⟩

end Soft

lemma Calm.soft (hx : Calm S x) : Soft S 1 x := fun _ p a ↦ (hx p a).le

lemma Calm.inv (hx : Calm S x) : Calm S x⁻¹ :=
  fun _ p a ↦ by rw [map_inv₀,map_inv₀,norm_inv,hx p,inv_one]

lemma Calm.ne [Nonempty (Emb K)] (hx : Calm S x) (hS : S.Nonempty) : x ≠ 0 := by
  rintro rfl
  simpa using hx hS.choose_spec Classical.ofNonempty

lemma Soft.div (hx : Soft S r x) (hy : Calm S y) : Soft S r (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul' hy.inv.soft

lemma Soft.tiny_nat (S : Finset Nat.Primes) (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ Soft S r (n : ℚ) := by
  have (p : Nat.Primes) : ∃ n : ℕ, 0 < n ∧ ‖(n : ℚ_[p.val])‖ ≤ r := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀
      (show (1:ℝ) < p.val by exact_mod_cast p.prop.one_lt))
    exact ⟨p.val ^ k, pow_pos p.prop.pos _, by rw [Nat.cast_pow,norm_pow,Padic.norm_p]; exact hk.le⟩
  choose f pos small using this
  refine ⟨_,Finset.prod_pos (s := S) (fun i _ ↦ pos i), rat.mpr fun p hp ↦ ?_⟩
  rw [Rat.cast_natCast, ← Finset.mul_prod_erase _ f hp,Nat.cast_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ..)).trans (small p)
