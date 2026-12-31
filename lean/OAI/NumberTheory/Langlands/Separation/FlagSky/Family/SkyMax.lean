module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyCompact
public import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyLaw
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Maximizing family
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.Separation.FlagSky.Family

open Score

variable {A : ℕ → Stage} {X : Obj A} (P : Family X)

theorem mem (n : ℕ) : MemLp (fun x => x) 2 (P.flag n).law := by
  simpa using (P.flag n).realizes.memLp (P.lp n)

theorem mass_eq : P.mass = ∫ x, |x| ∂(P.flag 1).law := by
  simpa [mass] using (P.flag 1).realizes.d1 (P.flag 1).grid.realizes_zero

theorem pay_eq : P.pay = Beacon.objective (fun n => (P.flag n).law) := by
  rw [pay, mass_eq, var, pair_self_eq_integral]
  rfl

private theorem bound : P.pay ≤ 9 - P.var 1 / 2 := by
  have b : P.beacon ≤ 8 := Beacon.bounded _
  suffices 2 * P.mass ≤ 1 + P.var 1 by unfold pay; linarith
  rw [mass_eq, ← integral_const_mul, var, pair_self_eq_integral]
  have i := (P.mem 1).integrable_sq
  calc
    _ ≤ ∫ x, 1 + x^2 ∂(P.flag 1).law :=
      integral_mono (((P.mem 1).integrable (by norm_num)).abs.const_mul _)
        ((integrable_const _).add i) (fun x => by dsimp; linarith [sq_abs x, sq_nonneg (|x|-1)])
    _ = _ := by rw [integral_add (integrable_const _) i]; simp

theorem var_nonneg (n : ℕ) : 0 ≤ P.var n := pair_self_nonneg _

theorem var_pos (h : 0 < P.pay) : 0 < P.var 1 := by
  by_contra! hz
  have eq : (fun n => (P.flag n).law) = fun _ => Measure.dirac 0 := by
    funext n
    have hv := P.variance n
    rw [hz.antisymm (P.var_nonneg _), mul_zero, var, pair_self_eq_integral,
      integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x => sq_nonneg x)
        (P.mem n).integrable_sq] at hv
    have ha : id =ᵐ[(P.flag n).law] (fun _ => (0:ℝ)) :=
      hv.mono fun _ hx => sq_eq_zero_iff.mp hx
    rw [← Measure.map_id (μ:=(P.flag n).law), Measure.map_congr ha]
    simp
  rw [P.pay_eq, eq, Beacon.objective, Beacon.at_zero] at h
  simp at h


variable {s : ℝ}

def scale (hs : 0 ≤ s) : Family X where
  flag n := (P.flag n).scale s
  lp n := by exact (P.lp n).scale _
  fixed n g h := by
    unfold act
    rw [RankHom.mapScore_scale]
    exact congrArg (·.scale s) (P.fixed n g h)
  growth := by
    obtain ⟨H,h⟩ := P.growth
    refine ⟨s^2*H, fun n => ?_⟩
    rw [scale_pair _ _ hs, pair_scale _ _ hs]
    linarith [mul_le_mul_of_nonneg_left (h n) (sq_nonneg s)]
  add n m := by rw [up_scale, up_scale, ← add_scale, P.add]

theorem flag_scale (hs : 0 ≤ s) (n : ℕ) :
    (P.scale hs).flag n = (P.flag n).scale s := rfl

theorem var_scale (hs : 0 ≤ s) (n : ℕ) :
    (P.scale hs).var n = s^2 * P.var n := by
  rw [var, var, flag_scale, scale_pair _ _ hs, pair_scale _ _ hs]; ring

theorem mass_scale (hs : 0 ≤ s) : (P.scale hs).mass = s * P.mass := by
  rw [mass, mass, flag_scale]
  have r := (P.flag 1).realizes
  have z := (P.flag 1).grid.realizes_zero
  rw [(r.scale hs).d1 z, r.d1 z]
  simp [abs_mul, abs_of_nonneg hs, integral_const_mul]

private theorem pay_pos (h : Starts A) :
    ∃ X : Obj A, ∃ P : Family X, 0 < P.pay := by
  obtain ⟨_,⟨_,r⟩,η,e,m⟩ := h
  obtain ⟨X,P,t,_⟩ := extract r
  have hp : 0 < P.mass := e.trans_le (ge_of_tendsto t m)
  let s := P.mass / (P.var 1 + 1)
  have vp : 0 < P.var 1 + 1 := by linarith [P.var_nonneg 1]
  have sp : 0 < s := div_pos hp vp
  refine ⟨_,P.scale sp.le,?_⟩
  rw [pay, mass_scale, var_scale]
  have h1 : s * P.var 1 < P.mass := by linarith [div_mul_cancel₀ P.mass vp.ne']
  exact add_pos_of_pos_of_nonneg (by linarith [mul_lt_mul_of_pos_left h1 sp]) (Beacon.nonneg _)

def Best : Prop := ∀ Y : Obj A, ∀ Q : Family Y, Q.pay ≤ P.pay

theorem maximize (h : Starts A) : ∃ X : Obj A, ∃ P : Family X, P.Best ∧ 0 < P.var 1 := by
  let S : Set ℝ := {r | ∃ X : Obj A, ∃ P : Family X, r = P.pay}
  have bd : BddAbove S := by
    use 9
    rintro _ ⟨X,P,rfl⟩
    linarith [P.bound, P.var_nonneg 1]
  obtain ⟨X,P,hp⟩ := pay_pos h
  have pm : P.pay ∈ S := ⟨_,P,rfl⟩
  have pos : 0 < sSup S := hp.trans_le (le_csSup bd pm)
  obtain ⟨x,r,z⟩ := diagonal (A:=A) 18 (fun _ a δ => sSup S - δ ≤ a.pay)
    (fun _ _ _ _ le h => (sub_le_sub_left le _).trans h) (by
      intro N δ d
      obtain ⟨_,⟨Y,Q,rfl⟩,hq⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨_,pm⟩)
        (max_lt pos (sub_lt_self _ d))
      obtain ⟨R,rep⟩ := Album.realizing Q
      exact ⟨_, (rep.ready (by linarith [(max_lt_iff.mp hq).1,Q.bound]) N δ d).and
        (rep.pay.eventually (le_mem_nhds (max_lt_iff.mp hq).2))⟩)
  obtain ⟨Y,Q,-,hi⟩ := extract r
  have hi' : sSup S ≤ Q.pay := by
    apply le_of_forall_pos_le_add
    intro ε e
    obtain ⟨_,lo,hi⟩ := ((z _ (half_pos e)).and (hi _ (half_pos e))).exists
    linarith
  exact ⟨_,Q, fun _ _ => (le_csSup bd ⟨_,_,rfl⟩).trans hi', Q.var_pos (pos.trans_le hi')⟩

end OAI.NumberTheory.Langlands.Separation.FlagSky.Family
