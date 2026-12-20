module

public import OAI.NumberTheory.RankCircuits.XL.EC.Astrolabe
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Star

open Reef Polynomial

variable {F : Type*} [Field F] [CharZero F] {E : WeierstrassCurve F}
  [E.IsShortNF] [E.IsElliptic] {a b : F}

lemma Pose.another (p : Pose E a b) {z : F} (ρ : IsPrimitiveRoot z 5)
    (d : F) (n : d ≠ 0) :
    ∃ Q : Pt E, Q ≠ 0 ∧ 5 • Q = 0 ∧ dex Q ^ 2 ≠ d := by
  by_contra! h
  let g : Fin 5 → F := fun i => z^i.val
  let poly : F[X] :=
    C d * (C (b^2)-C (a*b)*X-C (a^2)*X^2)^2 - (C (D a b)*X)^2
  have inj : Function.Injective g := fun i j e => Fin.ext (ρ.pow_inj i.isLt j.isLt e)
  have zero : poly = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero poly inj
    · intro i
      obtain ⟨Q,q,t,e⟩ := p.rotor (z := g i) (by
        dsimp [g]; rw [pow_right_comm,ρ.pow_eq_one,one_pow])
      simp only [poly,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
      rw [← h Q q t,← mul_pow,e,sub_self]
    · rw [Fintype.card_fin]
      rw [show 5 = Nat.succ 4 from rfl,Nat.lt_succ_iff]
      unfold poly
      compute_degree!
  have := congrArg (eval 0) zero
  simp [poly,n,p.b_ne] at this

section
omit [CharZero F] [E.IsShortNF] [E.IsElliptic]

lemma dex_neg (P : Pt E) : dex (-P) = dex P := by simp [dex]

lemma span {P : Pt E} (n : P ≠ 0) (t : 5 • P = 0) :
    ∃ f : ZMod 5 →+ Pt E, ∀ i ≠ 0, f i ≠ 0 ∧ dex (f i)^2 = dex P^2 := by
  let f := ZMod.lift 5 ⟨zmultiplesHom _ P,by simpa⟩
  have one : f 1 = P := by
    unfold f
    rw [← Int.cast_one (R := ZMod 5),ZMod.lift_coe]
    simp
  have two : f 2 = 2 • P := by rw [two_smul,← one,← map_add]; congr 1
  have d : dex (2 • P) = -dex P := by
    rw [dex,turn_twice t,Pt.x_neg,dex,neg_sub]
  have cases' : ∀ i : ZMod 5, i ≠ 0 → i = 1 ∨ i = 2 ∨ i = -1 ∨ i = -2 := by decide
  refine ⟨f,fun i k => ?_⟩
  rcases cases' i k with rfl|rfl|rfl|rfl <;> simp [one,two,n,dex_neg,d,turn_ne n t]

end

lemma Pose.grid (p : Pose E a b) {z : F} (ρ : IsPrimitiveRoot z 5) :
    ∃ f : ZMod 5 × ZMod 5 →+ Pt E, Function.Injective f := by
  obtain ⟨P,n,t,_⟩ := p.jump
  have h : dex P ≠ 0 := sub_ne_zero.mpr (turn_apart n t).symm
  obtain ⟨Q,m,u,k⟩ := p.another ρ _ (pow_ne_zero 2 h)
  obtain ⟨f,x⟩ := span n t
  obtain ⟨g,y⟩ := span m u
  refine ⟨f.coprod g,(injective_iff_map_eq_zero _).mpr ?_⟩
  rintro ⟨i,j⟩ e
  change f i + g j = 0 at e
  by_cases a : i = 0
  · rw [a,map_zero,zero_add] at e
    have b : j = 0 := by_contra fun r => (y _ r).1 e
    rw [a,b]; rfl
  have b : j ≠ 0 := by
    rintro rfl
    rw [map_zero,add_zero] at e
    exact (x _ a).1 e
  exfalso
  apply k
  rw [← (y _ b).2, ← (x _ a).2, add_eq_zero_iff_eq_neg.mp e,dex_neg]
