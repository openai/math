module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ang.AngleEnergy
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.ProfileDense
public import OAI.NumberTheory.Langlands.BTDefs
public import OAI.NumberTheory.Langlands.CAT0Defs
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Orthogonal

/-!
# From seeds to an apartment: finite meets

Square oracle (MT6). In a metric BT lattice, suppose order and
L² distances are respected on the true taps (a seed closed under max
and average). Then the same is true for finite meets of these, interpreted
as lattice meets.

Main idea. Suppose already distances are exact on n-fold meets,
in particular on a pair x,y where x is an n-fold meet and y a seed.
Then so is their max: in function-space it has an n-fold representative,
equal in BT because it dominates and has the correct distances to x,y
(Pythagorean trick).
Triangles x,y,z thus satisfy the Euclidean midpoint formula, using
an n-fold representative of the functional midpoint.
So distance from meet to z is exact by sorting and CAT(0).
Nothing more than this is needed for distance induction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ang

open Analysis.Langlands.Square Filter

structure Seed (X : Type*) [Lattice X] [MetricSpace X] where
  w : ℝ
  F : Profile → X
  dist_sq {p q} (hp : IsTap p) (hq : IsTap q) :
    dist (F p) (F q) ^ 2 = D w p q
  mono {p q} (hp : IsTap p) (hq : IsTap q) (h : p ≤ q) :
    F p ≤ F q

namespace Seed

variable {X : Type*} [Lattice X] [MetricSpace X]
  (s : Seed X)

inductive Pack : ℕ → Profile → X → Prop
  | single {n p} (hp : IsTap p) : Pack n p (s.F p)
  | cons {n p x q} (h : Pack n p x) (hq : IsTap q) :
      Pack (n+1) (p ⊓ q) (x ⊓ s.F q)

def Rep (p : Profile) (x : X) : Prop := ∃ n, s.Pack n p x

variable {s} {n : ℕ} {p q r : Profile} {x y z : X}

lemma Pack.reg (h : s.Pack n p x) : Reg p := by
  induction h with
  | single hp => exact hp.reg
  | cons _ hq ih => exact ih.inf hq.reg

lemma Pack.up (h : s.Pack n p x) {m} (hm : n ≤ m) : s.Pack m p x := by
  induction h generalizing m with
  | single hp => exact .single hp
  | cons _ hq ih =>
    cases m with
    | zero => omega
    | succ _ => exact .cons (ih (by omega)) hq

lemma Rep.single (s : Seed X) (hp : IsTap p) : s.Rep p (s.F p) :=
  ⟨0,.single hp⟩

lemma Rep.reg (h : s.Rep p x) : Reg p := h.choose_spec.reg

lemma Rep.inf (h : s.Rep p x) (k : s.Rep q y) : s.Rep (p ⊓ q) (x ⊓ y) := by
  rcases h with ⟨n,h⟩
  rcases k with ⟨m,k⟩
  induction k with
  | single hq => exact ⟨_, h.cons hq⟩
  | cons _ hq ih =>
    rw [← inf_assoc, ← inf_assoc x]
    exact ⟨_, ih.choose_spec.cons hq⟩

lemma rep_poly (s : Seed X) (hp : ShadePoly p) : ∃ x, s.Rep p x := by
  induction hp with
  | tap ht => exact ⟨_, Rep.single s ht⟩
  | inf _ _ ih jh => exact ⟨_,ih.choose_spec.inf jh.choose_spec⟩

private lemma mid (h : s.Pack n p x) (hq : IsTap q) :
    ∃ y, s.Pack n (half p q) y := by
  induction h with
  | single hp => exact ⟨_, .single (tap_half hp hq)⟩
  | cons _ ht ih =>
    rw [half_inf]
    exact ⟨_, ih.choose_spec.cons (tap_half ht hq)⟩

private lemma upper (h : s.Pack n p x) (hq : IsTap q) :
    ∃ y, s.Pack n (p ⊔ q) y ∧ x ≤ y ∧ s.F q ≤ y := by
  induction h with
  | single hp =>
    have hs := hp.sup hq
    exact ⟨_, .single hs, s.mono hp hs le_sup_left, s.mono hq hs le_sup_right⟩
  | cons _ ht ih =>
    obtain ⟨_,h,he,hf⟩ := ih
    have hs := ht.sup hq
    rw [sup_inf_right]
    exact ⟨_, h.cons hs, inf_le_inf he (s.mono ht hs le_sup_left),
      le_inf hf (s.mono hq hs le_sup_right)⟩

private def Good (s : Seed X) (n : ℕ) : Prop :=
  ∀ ⦃p q x y⦄, s.Pack n p x → s.Pack n q y → dist x y ^ 2 = D s.w p q

variable [Ranked X] [BT X] [BTMetric X]

private lemma zip (g : Good s n) (h : s.Pack n p x) (hq : IsTap q) :
    s.Pack n (p ⊔ q) (x ⊔ s.F q) := by
  obtain ⟨y,hy,hx,hf⟩ := upper h hq
  rwa [← eq_sup_of_right_angle hx hf]
  rw [g h hy, g (.single hq) hy, g h (.single hq), D_sup _ h.reg hq.reg]
variable [CAT0 X]

private lemma next (g : Good s n) (hr : Reg r)
    (hz : ∀ ⦃q y⦄, s.Pack n q y → dist y z ^ 2 = D s.w q r)
    (h : s.Pack (n+1) p x) :
    dist x z ^ 2 = D s.w p r := by
  cases h with
  | single hp => exact hz (.single hp)
  | @cons _ p x q h hq =>
    obtain ⟨y,hy⟩ := mid h hq
    have k : s.Pack n q (s.F q) := .single hq
    have e := dist_zip_exact (x := x) (y := s.F q) (z := z) y
      (by rw [g h hy,g k hy,g h k,D_half _ h.reg hq.reg hy.reg,D_self,mul_zero,zero_add])
      (by rw [hz h,hz k,hz hy,g h k,D_half _ h.reg hq.reg hr])
    rw [hz (zip g h hq), hz h, hz k, ← D_zip _ h.reg hq.reg hr] at e
    exact add_left_cancel e

private lemma good (s : Seed X) (n : ℕ) : Good s n := by
  induction n with
  | zero =>
    intro p q x y h k
    cases h with | single hp =>
    cases k with | single hq =>
    exact s.dist_sq hp hq
  | succ n ih =>
    intro p q x y h k
    refine next ih k.reg ?_ h
    intro _ _ f
    rw [dist_comm, D_comm]
    exact next ih f.reg (fun _ _ i => ih i f) k

lemma Rep.dist_sq (h : s.Rep p x) (k : s.Rep q y) :
    dist x y ^ 2 = D s.w p q := by
  rcases h with ⟨_,h⟩
  rcases k with ⟨_,k⟩
  exact good s _ (h.up (le_max_left ..)) (k.up (le_max_right ..))

lemma Rep.mono (h : s.Rep p x) (k : s.Rep q y) (e : p ≤ᵐ[ω] q) :
    x ≤ y := by
  rw [← inf_eq_left, ← dist_eq_zero, ← sq_eq_zero_iff, (h.inf k).dist_sq h]
  exact D_of_eq _ (e.mono fun _ i => inf_eq_left.mpr i)

end Seed

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ang
