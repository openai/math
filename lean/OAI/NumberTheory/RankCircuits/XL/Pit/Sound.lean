module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Crew

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Crew
variable {E : Face p} {R : Rotor E} {ι : Type} [Finite ι] (S : Crew R ι)

lemma generate (P : Subalgebra ℤ_[p] (ι → QL p))
    (hx : ∀ i, S.x i ∈ P) (hy : ∀ i, S.y i ∈ P) (hw : ∀ i, S.w i ∈ P) :
    EntriesIn P S.z := by
  apply pool_test
  intro T cut
  let U := (pool S.z).toSubmodule
  let K := T.ker.toSubmodule
  have fg : U.FG := pool_fg _
  have hit {x} (h : x ∈ U) (g : x ∈ P) : x ∈ K := cut ⟨h,g⟩
  have light {x y} (vx : x ∈ U) (vy : y ∈ U)
      (rx : ∀ i, Reduces (x i) 0) (ry : ∀ i, Reduces (y i) 0) :
      x*y ∈ K := by
    refine ⟨(pool _).mul_mem vx vy,?_⟩
    rw [T.mul vx vy rx ry,mul_zero,zero_mul,add_zero]
  have kill {x y} (vx : x ∈ U) (ky : y ∈ K)
      (ry : ∀ i, Reduces (y i) 0) : x*y ∈ K := by
    obtain ⟨t,rt⟩ := T.dry x vx
    refine ⟨(pool _).mul_mem vx ky.1,?_⟩
    rw [T.mul vx ky.1 rt ry,ky.2,mul_zero,mul_zero,add_zero]
  have span : ∀ x ∈ U, 𝔭 p • x ∈ K := by
    intro x vx
    rw [Algebra.smul_def,mul_comm]
    exact kill vx (T.ker.algebraMap_mem _) (fun _ => ink_reduces_iff.mpr (red_p p))
  have kc : ∀ g, S.c g ∈ K := by
    refine Sight.pass U K fg span R.down_ok _ E.red_sink S.c S.ct_c S.pool_c
      (fun _ => by rw [pin_c]; exact zero_mem _) (fun i => hit (S.pool_c _) (hw i))
      (fun g h => ?_)
    rw [c_law]
    exact K.add_mem (light (S.pool_c _) (S.pool_a _) (S.red_c _) (S.red_a _))
      (K.smul_mem _ (light (S.pool_c _) (S.pool_e _) (S.red_c _) (S.red_e _)))
  have ka : ∀ g, S.a g ∈ K := by
    refine Sight.pass U K fg span R.gate.flat_ok 1 (fun _ => map_one _) S.a S.ct_a S.pool_a
      (fun n => (n rfl).elim) (fun i => hit (S.pool_a _) (hx i)) (fun g h => ?_)
    rw [a_law]
    exact K.add_mem (light (S.pool_a _) (S.pool_a _) (S.red_a _) (S.red_a _))
      (K.smul_mem _ (kill (S.pool_b _) (kc _) (S.red_c _)))
  have ke (g) : S.e g ∈ K := by
    rw [← add_sub_cancel_right (S.e g) (S.a g),det]
    exact K.sub_mem (K.sub_mem (kill (S.pool_b _) (kc _) (S.red_c _))
      (light (S.pool_a _) (S.pool_e _) (S.red_a _) (S.red_e _))) (ka _)
  have kb : ∀ g, S.b g ∈ K := by
    refine Sight.pass U K fg span R.up_ok _ E.red_rise S.b S.ct_b S.pool_b
      (fun _ => by rw [pin_b]; exact zero_mem _) (fun i => hit (S.pool_b _) (hy i))
      (fun g h => ?_)
    rw [b_law]
    exact K.add_mem (kill (S.pool_b _) (ke _) (S.red_e _))
      (K.smul_mem _ (kill (S.pool_b _) (ka _) (S.red_a _)))
  exact T.jet_zero.mpr (S.entries _ ka kb kc ke)

end Crew
end OAI.NumberTheory.RankCircuits.XL.Pit
