module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Bridge
public import Mathlib.RingTheory.Polynomial.Basic

/-! # Adjoining one element -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

lemma mul_pow_mem_adj (hx : x ∈ M) (y : F) (n : ℕ) : x * y ^ n ∈ adj M y :=
  Span.mul_mem hx (mem_hull ⟨n,rfl⟩)

lemma adj_le : adj M x ≤ N ↔ ∀ a ∈ M, ∀ n : ℕ, a * x ^ n ∈ N := by
  rw [adj, mul_hull_le]
  exact ⟨fun h _ g n => h g ⟨n,rfl⟩, fun h => by rintro _ _ g ⟨_,rfl⟩; exact h _ g _⟩

lemma le_adj (M : Span F) (x : F) : M ≤ adj M x := by
  intro a h
  simpa using mul_pow_mem_adj h x 0

lemma adj_mono (h : M ≤ N) (x : F) : adj M x ≤ adj N x := by
  unfold adj
  silk

lemma adj_induction {p : F → Prop} (zero : p 0)
    (add : ∀ ⦃a b⦄, p a → p b → p (a+b))
    (base : ∀ a ∈ M, ∀ n : ℕ, p (a * x ^ n))
    (hy : y ∈ adj M x) : p y := by
  refine mul_hull_induction zero add ?_ hy
  rintro a _ h ⟨n,rfl⟩
  exact base a h n

lemma adj_eq_mul (M : Span F) (x : F) : adj M x = M * adj 1 x := by
  simp [adj]

lemma adj_mul (M N : Span F) (x : F) : adj M x * adj N x = adj (M * N) x := by
  let H := hull (Set.range fun k : ℕ => x ^ k)
  have b : Box H := by
    refine ⟨Span.one_le.mpr (mem_hull ⟨0,pow_zero _⟩), hull_mul_hull_le.mpr ?_⟩
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact mem_hull ⟨i+j,pow_add ..⟩
  change M * H * (N * H) = M * N * H
  rw [mul_mul_mul_comm]
  silk

lemma Over.adj (h : Over R M) (x : F) : Over (adj R x) (adj M x) := by
  rw [Over, adj_mul]
  exact adj_mono h _

lemma adj_add (M N : Span F) (x : F) : adj M x + adj N x = adj (M + N) x := by
  simp [adj, add_mul]

lemma Pocket.adj (h : Pocket R M) (x : F) : Pocket (adj R x) (adj M x) :=
  ⟨h.over.adj _, adj_mono h.le _⟩

lemma Box.box_adj (r : Box R) (x : F) : Box (adj R x) :=
  ⟨r.one.trans (le_adj _ _), r.over.adj _⟩

lemma Box.mem_adj (r : Box R) (x : F) : x ∈ adj R x := by
  simpa using mul_pow_mem_adj r.one_mem x 1

lemma Box.adj_le (r : Box R) (s : Box S) :
    adj R x ≤ S ↔ R ≤ S ∧ x ∈ S :=
  ⟨fun h => ⟨(le_adj _ _).trans h, h (r.mem_adj x)⟩,
    fun ⟨_,_⟩ => Silk.adj_le.mpr fun _ _ _ => by silk⟩

lemma Over.adj_eq_mul (h : Over R M) (r : Box R) (x : F) : Silk.adj M x = M * Silk.adj R x := by
  unfold Silk.adj
  silk

open Polynomial

lemma eval_mem_adj {p : F[X]} (h : ∀ i, p.coeff i ∈ M) (x : F) :
    p.eval x ∈ adj M x := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_pow_mem_adj (h i) x i

lemma mem_adj : y ∈ adj M x ↔ ∃ p : F[X], (∀ i, p.coeff i ∈ M) ∧ p.eval x = y := by
  refine ⟨?_, by rintro ⟨p,h,rfl⟩; exact eval_mem_adj h _⟩
  refine adj_induction (p := fun y => ∃ p : F[X], (∀ i, p.coeff i ∈ M) ∧ p.eval x = y)
    ⟨0,by simp⟩ ?_ ?_
  · rintro a b ⟨p,h,rfl⟩ ⟨q,g,rfl⟩
    exact ⟨p+q,fun i => by rw [coeff_add]; exact add_mem (h i) (g i), eval_add⟩
  · intro a ha n
    refine ⟨monomial n a, ?_, eval_monomial ..⟩
    intro i
    rw [coeff_monomial]
    split <;> silk

lemma Box.eval₂_mem_adj (r : Box R) (p : Polynomial r.ring) (x : F) :
    p.eval₂ r.ring.subtype x ∈ adj R x := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_pow_mem_adj (p.coeff i).prop x i

lemma Box.mem_adj_iff (r : Box R) :
    y ∈ adj R x ↔ ∃ p : Polynomial r.ring, p.eval₂ r.ring.subtype x = y := by
  refine ⟨?_, by rintro ⟨p,rfl⟩; exact r.eval₂_mem_adj p x⟩
  refine adj_induction
    (p := fun y => ∃ p : Polynomial r.ring, p.eval₂ r.ring.subtype x = y)
    ⟨0,by simp⟩ ?_ ?_
  · rintro a b ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p+q,eval₂_add ..⟩
  · intro a ha n
    exact ⟨monomial n ⟨a,ha⟩, eval₂_monomial ..⟩

lemma Box.noeth_adj (r : Box R) (h : Noeth R R) (x : F) :
    Noeth (adj R x) (adj R x) := by
  have := r.noetherian_ring.mpr h
  let f := (eval₂RingHom r.ring.subtype x).codRestrict (r.box_adj x).ring
    (fun p => r.eval₂_mem_adj p x)
  refine (r.box_adj x).noetherian_ring.mp (isNoetherianRing_of_surjective _ _ f ?_)
  rintro ⟨y,hy⟩
  obtain ⟨p,e⟩ := r.mem_adj_iff.mp hy
  exact ⟨p,Subtype.ext e⟩

lemma FG.adj (h : FG R M) (r : Box R) (x : F) : FG (adj R x) (adj M x) := by
  rw [(h.over r).adj_eq_mul r x, mul_comm]
  exact h.extend r (r.box_adj x) (le_adj _ _)

lemma Noeth.adj (h : Noeth R M) (r : Box R) (x : F) : Noeth (adj R x) (adj M x) := by
  by_cases ne : M = 0
  · rw [ne, adj_eq_mul 0, zero_mul]
    exact .zero _
  exact (r.noeth_adj (h.ring_of_nonzero r ne) x).of_fg (r.box_adj x) (h.fg.adj r x)

lemma adj_comm (M : Span F) (x y : F) : adj (adj M x) y = adj (adj M y) x := by
  unfold adj
  silk +rotate

lemma shift_adj (M : Span F) (x : F) : ⌜x⌝ * adj M x ≤ adj M x := by
  rw [mul_comm, ← Span.le_div, adj_le]
  intro a ha n
  silk [mul_pow_mem_adj ha x (n+1)]

lemma adj_le_of_shift (s : ⌜x⌝ * N ≤ N) (h : M ≤ N) : adj M x ≤ N :=
  adj_le.mpr fun _ _ _ => by silk

lemma adj_eq_of_shift (s : ⌜x⌝ * M ≤ M) : adj M x = M :=
  le_antisymm (adj_le_of_shift s le_rfl) (le_adj _ _)

lemma adj_step (M : Span F) (x : F) : adj M x = M + ⌜x⌝ * adj M x := by
  refine le_antisymm (adj_le_of_shift ?_ (by silk)) ?_ <;>
    silk [shift_adj M x, le_adj M x]

lemma adj_laurent (M : Span F) (x : F) :
    adj (adj M x) x⁻¹ = adj M x + adj M x⁻¹ := by
  refine le_antisymm (adj_le_of_shift ?_ (by silk)) ?_
  · silk [adj_step M x, le_adj M x⁻¹, shift_adj M x⁻¹]
  · silk [le_adj (adj M x) x⁻¹, adj_mono (le_adj M x) x⁻¹]

lemma fg_adj_iff (r : Box R) :
    FG (adj R x) M ↔ ∃ L, FG R L ∧ adj L x = M := by
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨_, FG.hull R s.finite_toSet, ?_⟩
    unfold adj
    silk +rotate
  · rintro ⟨L,g,rfl⟩
    exact g.adj r x

lemma twist_mono (nx : x ≠ 0) (s : ⌜x⁻¹⌝ * M ≤ M) :
    Monotone fun n : ℕ => ⌜x ^ n⌝ * M := monotone_nat_of_le_succ fun _ => by silk

lemma adj_iSup (M : Span F) (x : F) :
    adj M x = ⨆ n : ℕ, ⌜x ^ n⌝ * M := by
  refine le_antisymm (adj_le.mpr fun _ _ n => ?_) (iSup_le fun n => ?_)
  · exact Span.mem_iSup n (by silk)
  · silk [le_adj M x, shift_adj M x]

lemma mem_adj_twist (nx : x ≠ 0) (s : ⌜x⁻¹⌝ * M ≤ M) :
    y ∈ adj M x ↔ ∃ n : ℕ, y ∈ ⌜x ^ n⌝ * M := by
  rw [adj_iSup, Span.directed_mem_iSup (twist_mono nx s).directed_le]

lemma mem_adj_inv (nx : x ≠ 0) (s : ⌜x⌝ * M ≤ M) :
    y ∈ adj M x⁻¹ ↔ ∃ n : ℕ, x ^ n * y ∈ M := by
  rw [mem_adj_twist (inv_ne_zero nx) (by simpa)]
  exact exists_congr fun n => by silk [inv_pow x n]

def powSet (x : F) : Set F := Set.range fun n : ℕ => x ^ n

lemma Box.powSet (r : Box R) (nx : x ≠ 0) (hx : x ∈ R) : Denom R (powSet x) where
  box := r
  le := by rintro _ ⟨n,rfl⟩; exact r.pow_mem hx n
  one := ⟨0,pow_zero x⟩
  mul := by rintro _ _ ⟨m,rfl⟩ ⟨n,rfl⟩; exact ⟨m+n,pow_add ..⟩
  ne := by rintro _ ⟨n,rfl⟩; exact pow_ne_zero n nx

lemma adj_inv_eq_den (nx : x ≠ 0) (s : ⌜x⌝ * M ≤ M) :
    adj M x⁻¹ = den M (powSet x) := by
  refine le_antisymm (fun y h => ?_) (den_le.mpr ?_)
  · obtain ⟨n,g⟩ := (mem_adj_inv nx s).mp h
    exact mem_den ⟨n,rfl⟩ g
  · rintro _ _ ⟨n,rfl⟩ g
    exact (mem_adj_inv nx s).mpr ⟨n,g⟩

lemma FG.twist (r : Box R) (nx : x ≠ 0) (h : FG R M)
    (n : Over (Silk.adj R x⁻¹) N) (le : M ≤ Silk.adj N x) :
    ∃ d : ℕ, ∀ k ≥ d, M ≤ ⌜x ^ k⌝ * N := by
  have m := twist_mono (M := N) nx (by silk [r.mem_adj x⁻¹])
  rw [adj_iSup] at le
  obtain ⟨d,g⟩ := h.compact r m.directed_le (fun _ => by silk [le_adj R x⁻¹]) le
  exact ⟨d,fun _ w => g.trans (m w)⟩

lemma FG.overlap (r : Box R) (nx : x ≠ 0) (h : FG (Silk.adj R x) M)
    (n : Over (Silk.adj R x⁻¹) N) (le : M ≤ Silk.adj N x) :
    ∃ d : ℕ, ∀ k ≥ d, Silk.adj M x⁻¹ ≤ M + ⌜x ^ k⌝ * N := by
  obtain ⟨L,g,rfl⟩ := (fg_adj_iff r).mp h
  obtain ⟨d,t⟩ := g.twist r nx n ((le_adj L x).trans le)
  refine ⟨d, fun k w => ?_⟩
  have v := adj_le_of_shift (x := x⁻¹) (h := t k w) (by silk [r.mem_adj x⁻¹])
  silk [adj_laurent L x]

end OAI.NumberTheory.RankCircuits.XL.Silk
