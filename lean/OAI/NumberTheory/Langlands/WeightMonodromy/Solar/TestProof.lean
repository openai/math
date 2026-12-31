module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Optics
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Surface
import OAI.NumberTheory.Langlands.LMS.TestGeometry
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.Tits

/-!
# Geometric inputs to Optics
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread LMS BTMetric

open _root_.Filter in
theorem qb : QB := by
  intro X _ _ _ f hf z
  refine ⟨_, ((titsEnd f).tendsto_Q (f 0) z).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Tits.Q, hf.speed, hf.titsEnd_ray ht]

theorem testRoute [SplitAPI] [HomogeneityAPI] [MundaneAPI] : TestRouteAPI where
  test {R V} _ O {A} m := by
    let S := O.sys O.base
    let a := rk (m.eval S)
    let n := m.shift (-a)
    let v := dist (n.eval S) 0 ^ 2
    let y t := Ticket.proof R (n.scale t)
    have hp j t : (y t).pt (O j) = n.path (O.sys j) t :=
      Ticket.pt_proof _ _
    have hr j t : rk (n.path (O.sys j) t) = 0 := by
      rw [n.rk_path_eq _ S]
      change t * rk (shift (m.eval S) (-a)) = 0
      rw [rk_shift, S.mass, one_mul, add_neg_cancel, mul_zero]
    have route : Route O y v := by
      constructor
      · exact fun {_} _ => {
          good j := by rw [Ticket.play_proof]; apply Thermal.good_test
          rank j := by rw [hp, hr]
        }
      · intros; rw [Ticket.play_proof]; apply HomogeneityAPI.anchored_test
      · intro j t _
        rw [hp]
        exact ((n.scale t).split _).centered (hr j t)
      · intro j; rw [hp, n.path_at_zero]
      · intros; rw [hp, hp, n.dist_path_eq _ S, mul_pow, sq_abs]
    refine ⟨y, v, a, ⟨route, ?_⟩,
      MundaneAPI.harvest route (fun _ _ => (Ticket.stamp_proof O _).2),
      (Ticket.stamp_proof O _).1⟩
    intro j t _
    rw [hp, Test.path_shift, shift_shift, mul_neg, neg_add_cancel, shift_zero]
    rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
