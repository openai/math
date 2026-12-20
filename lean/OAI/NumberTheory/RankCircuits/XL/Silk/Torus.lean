module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Adj

/-! # Synthetic Laurent polynomials -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z t : F} {n : ℕ}

open Polynomial

/-- An indeterminate relative to the coefficient span. -/
structure Fresh (K : Span F) (t : F) : Prop where
  ne : t ≠ 0
  free (p : F[X]) : (∀ i, p.coeff i ∈ K) → p.eval t = 0 → p = 0

lemma Fresh.sub (f : Fresh K t) (le : R ≤ K) : Fresh R t :=
  ⟨f.ne,fun p hp => f.free p (fun i => le (hp i))⟩

def torus (R : Span F) (t : F) : Span F :=
  adj (adj R t) t⁻¹

lemma box_torus (r : Box R) (t : F) : Box (torus R t) :=
  (r.box_adj t).box_adj t⁻¹

lemma adj_le_torus (M : Span F) (t : F) : adj M t ≤ torus M t := le_adj _ _

lemma le_torus (M : Span F) (t : F) : M ≤ torus M t :=
  (le_adj _ _).trans (adj_le_torus _ _)

lemma mem_torus (nt : t ≠ 0) :
    x ∈ torus M t ↔ ∃ k : ℕ, t ^ k * x ∈ adj M t :=
  mem_adj_inv nt (shift_adj M t)

lemma Box.torus_le (r : Box R) (s : Box S) :
    torus R t ≤ S ↔ R ≤ S ∧ t ∈ S ∧ t⁻¹ ∈ S := by
  rw [torus,(r.box_adj t).adj_le s,r.adj_le s,and_assoc]

lemma unit_torus (r : Box R) (nt : t ≠ 0) : UnitAt (torus R t) t :=
  let h := ((r.torus_le (box_torus r t)).mp le_rfl).2
  ⟨nt,h.1,h.2⟩

lemma torus_mul (r : Box R) (o : Over R M) (t : F) :
    torus R t * M = torus M t := by
  unfold torus adj
  silk +rotate

lemma Over.torus (h : Over R M) (t : F) : Over (torus R t) (torus M t) :=
  (h.adj t).adj t⁻¹

namespace Fresh
variable (f : Fresh K t) {p q : F[X]}
include f

lemma inj (hp : ∀ i, p.coeff i ∈ K) (hq : ∀ i, q.coeff i ∈ K)
    (e : p.eval t = q.eval t) : p = q :=
  sub_eq_zero.mp (f.free _
    (fun i => by rw [coeff_sub]; exact sub_mem (hp i) (hq i))
    (by rw [eval_sub,e,sub_self]))

lemma eval_adj (hp : ∀ i, p.coeff i ∈ K) (le : M ≤ K)
    (h : p.eval t ∈ adj M t) (i : ℕ) : p.coeff i ∈ M := by
  obtain ⟨q,hq,e⟩ := mem_adj.mp h
  rw [f.inj hp (fun i => le (hq i)) e.symm]
  exact hq i

lemma eval_torus (hp : ∀ i, p.coeff i ∈ K) (le : M ≤ K)
    (h : p.eval t ∈ torus M t) (i : ℕ) : p.coeff i ∈ M := by
  obtain ⟨k,g⟩ := (mem_torus f.ne).mp h
  rw [← coeff_X_pow_mul p k i]
  refine f.eval_adj ?_ le ?_ _
  · intro n
    rw [coeff_X_pow_mul']
    split
    · exact hp _
    · exact zero_mem _
  · rwa [eval_mul,eval_pow,eval_X]

lemma flat (k : Box K) (r : Box R) (le : R ≤ K) (one : 1 ≤ M) (w : M ≤ K) :
    torus R t / M = torus R t * (R / M) := by
  have b := box_torus r t
  have l := le_torus R t
  have u := unit_torus r f.ne
  refine le_antisymm (fun x hx => ?_) (by silk)
  rw [torus_mul r (by silk), mem_torus f.ne]
  obtain ⟨d,g⟩ := (mem_torus f.ne).mp (by silk : x ∈ torus R t)
  obtain ⟨q,hq,e⟩ := mem_adj.mp g
  refine ⟨d,mem_adj.mpr ⟨q,?_,e⟩⟩
  intro i
  refine Span.mem_div.mpr (fun y hy => ?_)
  rw [← coeff_mul_C]
  refine f.eval_torus ?_ le ?_ _
  · intro j
    rw [coeff_mul_C]
    silk [hq j]
  · rw [eval_mul,e,eval_C]
    silk

private lemma test (r : Box R) (le : R ≤ K)
    (p : Pocket R I) (hz : z ∈ R)
    (n : ℕ) (hx : x ∈ adj R t)
    (e : t ^ n - (t-z) * x ∈ torus R t * I) :
    z ^ n ∈ I := by
  rw [torus_mul r p.over] at e
  obtain ⟨q,hq,rfl⟩ := mem_adj.mp hx
  have w : (X ^ n - (X - C z) * q).eval z ∈ adj I z := by
    refine eval_mem_adj (f.eval_torus ?_ (p.le.trans le) ?_) _
    · intro i
      rw [sub_mul,coeff_sub,coeff_X_pow,coeff_sub,coeff_C_mul,←pow_one (X : F[X]),coeff_X_pow_mul']
      split_ifs <;> silk [hq i,hq (i-1)]
    · simpa
  rw [adj_eq_of_shift (by silk)] at w
  simpa using w

lemma proper_origin (r : Box R) (le : R ≤ K)
    (p : Pocket R I) (proper : ¬1 ≤ I) :
    ¬1 ≤ ⌜t⌝ * adj R t + torus R t * I := by
  intro bad
  obtain ⟨_,h,e⟩ := Span.mem_add_iff.mp (Span.one_le.mp bad)
  obtain ⟨x,hx,rfl⟩ := mem_atom_mul.mp h
  apply proper
  rw [Span.one_le]
  simpa using f.test r le p (zero_mem _) 0 hx (by simpa)

lemma proper_diag (r : Box R) (le : R ≤ K)
    (p : Pocket R I) (hz : z ∈ R) (sep : ∀ n : ℕ, z ^ n ∉ I) :
    ¬1 ≤ torus R t * (⌜t-z⌝ + I) := by
  rw [mul_add,mul_comm _ ⌜_⌝]
  intro bad
  obtain ⟨_,h,e⟩ := Span.mem_add_iff.mp (Span.one_le.mp bad)
  obtain ⟨x,hx,rfl⟩ := mem_atom_mul.mp h
  obtain ⟨n,g⟩ := (mem_torus f.ne).mp hx
  apply sep n
  apply f.test r le p hz n g
  rw [mul_left_comm, ←mul_one_sub]
  silk [box_torus r t,unit_torus r f.ne]

end Fresh

end OAI.NumberTheory.RankCircuits.XL.Silk
