module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Rees

/-! # Sampling on the extended Rees ring -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

universe u
variable {F : Type u} [Field F]
variable {R m E P I S M : Span F} {X Y Z t a b c : F} {d r n : ℕ}

local notation "x" => (t ^ d * X)
local notation "y" => (t ^ d * Y)
local notation "z" => (t * Z)


lemma Span.expand (M N : Span F) (k : ℕ) :
    (M + N) ^ (k+1) ≤ M * (M+N) ^ k + N ^ (k+1) := by
  induction k with
  | zero => simp
  | succ k ih => silk

lemma tied.reduce (l : Local R m) {k : ℕ} (q : tied R m X Y Z d (k+1))
    (f : FG R M) (hx : X ∈ M) (hz : Z ^ d ∈ M) :
    (M + R * ⌜Y⌝) ^ (k+1) ≤ M * (M + R * ⌜Y⌝) ^ k := by
  let K := M + R * ⌜Y⌝
  have o := f.over l.box
  have fg : FG R K := f.add (FG.atom _ _)
  refine l.nak (fg.pow l.box (Nat.succ_pos _)) (by silk)
    ((Span.expand M (R * ⌜Y⌝) k).trans ?_)
  obtain ⟨a,b,ua,ub,h⟩ := q
  rw [pow_mul,knot] at h
  rw [mul_pow,←atom_pow]
  silk [X * X ^ k, Z^d * (Z^d)^k]

namespace Rees
variable (h : Rees R m E X Y Z t d r)
include h

lemma parameters (p : PrimeAt R P) (hx : x ∈ P) (hz : z ∈ P) : m ≤ P := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h.petal.big)
  have q : Silk.tied R m x y z d (k+1) := h.petal.relation
  have f := h.surface.noeth.small p.pocket.over p.pocket.le
  have red := q.reduce h.point f hx (by silk [h.petal.dp])
  have hy := h.point.pocket.le h.vars.2.1
  have : y ∈ P := by
    by_contra n
    exact p.outside_pow hy n (k+1) (by silk)
  silk [h.petal.gen]

local notation "B" => torus R t

lemma sample_torus (ha : a ∈ R) (ub : UnitAt R b) :
    ∃ I, Pocket B I ∧ ¬1 ≤ I ∧ t ∈ m + I ∧ X - a ∈ I ∧ Z - b ∈ I := by
  have point := h.point
  let c := z / b
  have cm : c ∈ m := by silk [h.vars]
  have cr := point.pocket.le cm
  have cb : z = c*b := (div_mul_cancel₀ z ub.ne).symm
  obtain ⟨P,p,xp,n⟩ := h.surface.broad (x - c ^ d * a) (by silk [h.petal.dp,h.vars])
  have nc : c ∉ P := fun bad => n (h.parameters p (by silk [h.petal.dp]) (by silk))
  have base := box_torus h.base t
  have le := Silk.le_torus R t
  have u := h.torus_unit
  let I := B * (⌜t-c⌝ + P)
  refine ⟨I, by silk,h.fresh.proper_diag h.base h.base.le_frac p.pocket cr
    (p.outside_pow cr nc), by silk, ?_,?_⟩
  · have : x - t ^ d * a ∈ I := by silk! [c ^ d * a - t ^ d * a]
    rw [←mul_sub] at this
    silk [u.pow base d]
  · have : z - t * b ∈ I := by rw [cb,←sub_mul]; silk
    rw [←mul_sub] at this
    silk

lemma sample_proper (p : Over E I) (proper : ¬ 1 ≤ I)
    (ht : t ∈ R + I) (hx : X ∈ R + I) (hz : Z ∈ R + I) :
    ¬ 1 ≤ E * m + I := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h.petal.big)
  have hk : 0 < k := Nat.lt_of_succ_lt_succ h.petal.big
  have point := h.point
  have box := h.box
  have vars := h.gen
  let M := R + R * ⌜X⌝ + R * ⌜Z^d⌝
  have le : M ≤ R + I := by
    -- I not ideal! need Z^d ∈ R+I via stability.
    silk
  have f : FG R M := ((FG.self R).add (FG.atom _ _)).add (FG.atom _ _)
  let K := M + R * ⌜Y⌝
  have fg : FG R K := f.add (FG.atom _ _)
  have red : K ^ (k+1) ≤ M * K ^ k := h.tied.reduce point f (by silk) (by silk)
  have e : E ≤ (K ^ k + I) / (K ^ k + I) := by
    refine (h.gen_iff (by silk)).mpr ?_
    silk
  intro bad
  have : K ^ k ≤ I :=
    point.nak (fg.pow h.base hk) (by silk) (by silk)
  silk

theorem sample (ha : a ∈ R) (ub : UnitAt R b) :
    ∃ J, Pocket E J ∧ ¬1 ≤ J ∧ t ∈ J ∧ X - a ∈ J ∧ Z - b ∈ J := by
  obtain ⟨I,p,n,tI,XI,ZI⟩ := h.sample_torus ha ub
  have g := h.gen
  have point := h.point
  have e : Over E I := by silk [h.le_torus]
  have w := h.sample_proper e n (by silk) (by silk) (by silk)
  exact ⟨E ⊓ (E * m + I),by silk [h.box]⟩

end Rees
end OAI.NumberTheory.RankCircuits.XL.Silk
