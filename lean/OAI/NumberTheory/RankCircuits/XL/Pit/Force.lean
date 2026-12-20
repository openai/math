module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Mark
public import OAI.NumberTheory.RankCircuits.XL.Pit.Dam

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Crew
open Rotor Wash

variable {E : Face p} {R : Rotor E} {ι : Type} (S : Crew R ι)
variable [Finite ι]

lemma a1 (g) : S.a g ∈ S.I 1 := S.tiny (S.pool_a _) (S.red_a _)
lemma e1 (g) : S.e g ∈ S.I 1 := S.tiny (S.pool_e _) (S.red_e _)
lemma b0 (g) : S.b g ∈ S.I 0 := S.start (S.pool_b _)

lemma c12 : ∀ g, S.c g ∈ S.I 12 := by
  refine S.I.climb 12 R.down_ok _ E.red_sink S.ct_c (fun _ => S.start (S.pool_c _))
    (fun _ => by rw [pin_c]; exact zero_mem _)
    (fun i => S.I.down (S.weight_w i) (R.ww_min i)) ?_
  intro m _ h g j
  rw [c_law]
  exact add_mem (S.I.mul (h _) (S.a1 _)) (S.I.sm _ (S.I.mul (h _) (S.e1 _)))

lemma a7 : ∀ g, S.a g ∈ S.I 7 := by
  refine S.I.climb 7 R.gate.flat_ok 1 (fun _ => map_one _) S.ct_a
    (fun _ => S.start (S.pool_a _)) (fun n => (n rfl).elim)
    (fun i => S.I.down (S.weight_x i) (R.wx_min i)) ?_
  intro m le h g j
  rw [a_law]
  exact add_mem (S.I.mul (h _) (S.a1 _)) (S.I.sm _ (S.I.prod (S.b0 _) (S.c12 _)))

lemma e7 (g) : S.e g ∈ S.I 7 := by
  rw [← add_sub_cancel_right (S.e g) (S.a g),det]
  exact sub_mem (sub_mem (S.I.prod (S.b0 _) (S.c12 _)) (S.I.prod (S.a7 _) (S.e1 _))) (S.a7 _)

lemma cancel (g) : S.e g + S.a g ∈ S.I 12 := by
  rw [det]
  exact sub_mem (S.I.prod (S.b0 _) (S.c12 _)) (S.I.prod (S.a7 _) (S.e7 _))

lemma across : S.I.Across S.a := by
  refine ⟨S.ct_a,fun g => S.I.down (S.a7 _), fun g h => ?_⟩
  rw [a_law]
  exact add_mem (S.I.prod (S.a7 _) (S.a7 _)) (S.I.sm _ (S.I.prod (S.b0 _) (S.c12 _)))

lemma upper (n : E.NorthRow) : S.x 0 * S.y 0 + S.x 1 * S.y 1 ∈ S.I 9 := by
  have d := Water.dam R.gate S.across.neg S.across S.ct_b S.b0 S.pin_b (by
    intro g h
    rw [← E.north n,b_law,Pi.neg_apply,add_sub_add_right_eq_sub,← mul_sub,sub_neg_eq_add]
    exact S.I.prod (S.b0 _) (S.cancel _))
  rw [Fin.sum_univ_two, ← R.up_long n] at d
  change S.y 0 * (-S.x 0 - S.x 0) + S.y 1 * (-S.x 1 - S.x 1) ∈ S.I 9 at d
  apply S.I.cancel_two (two_ne E.odd)
  convert neg_mem d using 1
  ring

end Crew
end OAI.NumberTheory.RankCircuits.XL.Pit
