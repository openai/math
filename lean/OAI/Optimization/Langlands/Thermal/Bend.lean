module

public import OAI.Optimization.Langlands.Thermal.Draft
import OAI.NumberTheory.Langlands.Score.Concavity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Concavity of response

Dye acts convexly or concavely on interpolations. In the direction
opposite to that needed on a cut, we can pay the error on top; and
response on top is affine.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}

section Dye

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {X Y : Score L}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)

include ha hb

theorem mean_mix (h : X.Bounded) (j : Y.Bounded) :
    (X.scale a + Y.scale b).mean = a*X.mean + b*Y.mean := by
  rw [Score.mean_add (h.scale a).l2.l1 (j.scale b).l2.l1, Score.mean_scale _ ha,
    Score.mean_scale _ hb]

theorem dye_mix (e : a+b=1) (t) (X Y : Score L) :
    let D := dye t (X.scale a + Y.scale b)
    let M := (dye t X).scale a + (dye t Y).scale b
    D ≤ M ∨ M ≤ D := by
  have f := X.realizes_fst Y
  have g := X.realizes_snd Y
  have d := ((f.scale ha).add (g.scale hb)).map _ (mono_dye t)
  have m := ((f.map _ (mono_dye t)).scale ha).add ((g.map _ (mono_dye t)).scale hb)
  have k (u v : ℝ) : Real.exp (t * (a*u+b*v)) ≤ a*Real.exp (t*u)+b*Real.exp (t*v) := by
    rw [show t*_=a*(t*u)+b*(t*v) by ring]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb e
  rcases le_total 0 t with ht | ht
  · left
    refine (d.le_iff m).mpr (.of_forall fun z => ?_)
    dsimp
    simpa [add_div, mul_div_assoc] using div_le_div_of_nonneg_right (k z.1 z.2) ht
  · right
    refine (m.le_iff d).mpr (.of_forall fun z => ?_)
    dsimp
    simpa [add_div, mul_div_assoc] using div_le_div_of_nonpos_of_le ht (k z.1 z.2)

def miss (a b t : ℝ) (X Y : Score L) (x : L) : ℝ :=
  a * (dye t X).pair (.ind x) + b * (dye t Y).pair (.ind x) -
    (dye t (X.scale a + Y.scale b)).pair (.ind x)

theorem miss_le (e : a+b=1) (t) (h : X.Bounded) (j : Y.Bounded) (x : L) :
    miss a b t X Y x ≤ 0 ∨ miss a b t X Y x ≤ miss a b t X Y ⊤ := by
  have hx := dye_bounded h t
  have hy := dye_bounded j t
  have m := (hx.scale a).add (hy.scale b)
  have d := dye_bounded ((h.scale a).add (j.scale b)) t
  have l := Score.pair_add_le (hx.scale a).l2 (hy.scale b).l2 (Score.bounded_ind x).l2
  rw [Score.scale_pair _ _ ha, Score.scale_pair _ _ hb] at l
  unfold miss
  rcases dye_mix ha hb e t X Y with g | g
  · right
    have k := cutpair_inc d m g (le_top (a := x))
    simp only [Score.pair_ind_top, mean_mix ha hb hx hy] at k ⊢
    linarith
  · left
    have k := cutpair_inc m d g (bot_le (a := x))
    simp at k
    linarith

end Dye

namespace Fresh

variable {P : Probe.{u} C} {A B : Weather.{u} C} (H : Fresh P A B)

variable {T U : Score P.L} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a + b = 1) (hc : 0 < c)

include ha hb e hc

theorem blow_mix (l n) :
    H.blow c l (T.scale a + U.scale b) n =
      (H.blow c l T n).scale a + (H.blow c l U n).scale b := by
  simp only [blow, ← IndepPair.tensor_scale, ← IndepPair.tensor_add]
  have v := (air_pos hc n).le
  rw [← Score.scale_add _ ha hb, e, Score.scale_one, Score.add_scale,
    Score.scale_scale _ ha v, Score.scale_scale _ hb v,
    Score.scale_scale _ v ha, Score.scale_scale _ v hb,
    mul_comm a, mul_comm b]

theorem rate_miss (l n x) :
    a * H.rate c l T n x + b * H.rate c l U n x -
      H.rate c l (T.scale a + U.scale b) n x =
    miss a b (C.a l) (H.blow c l T n) (H.blow c l U n) x / air c n := by
  simp only [H.rate_as_pair, H.blow_mix ha hb e hc, miss]
  rw [show b = 1-a by linarith]
  ring

theorem concave (l) (h : T.Bounded) (j : U.Bounded) (x) :
    a * H.wind c l T x + b * H.wind c l U x ≤ H.wind c l (T.scale a + U.scale b) x := by
  obtain ⟨x, rfl⟩ := B.onto x
  let V := T.scale a + U.scale b
  have m : V.Bounded := (h.scale _).add (j.scale _)
  let d (y) := a * H.wind c l T y + b * H.wind c l U y - H.wind c l V y
  have lim (y : B.Rep) :
      Tendsto (fun n =>
        miss a b (C.a l) (H.blow c l T n) (H.blow c l U n) (y.val n) / air c n)
        sky (𝓝 (d (B.cls y))) :=
    ((((H.lim_rate_rep hc l h y).const_mul a).add
      ((H.lim_rate_rep hc l j y).const_mul b)).sub (H.lim_rate_rep hc l m y)).congr
        (fun n => H.rate_miss ha hb e hc l n _)
  have z : d (B.cls ⊤) = 0 := by
    rw [B.cls_top]
    unfold d
    rw [wind_top _ hc _ h, wind_top _ hc _ j, wind_top _ hc _ m, mean_mix ha hb h j]
    ring
  suffices d (B.cls x) ≤ max 0 (d (B.cls ⊤)) by
    rw [z, max_self] at this
    exact sub_nonpos.mp this
  refine le_of_tendsto_of_tendsto' (lim x) (tendsto_const_nhds.max (lim ⊤)) (fun n => ?_)
  rcases miss_le ha hb e (C.a l) (H.blow_bounded h c l n) (H.blow_bounded j c l n)
      (x.val n) with g | g
  · exact le_max_of_le_left (div_nonpos_of_nonpos_of_nonneg g (air_pos hc n).le)
  · exact le_max_of_le_right (div_le_div_of_nonneg_right g (air_pos hc n).le)

end Fresh
end OAI.Optimization.Langlands.Thermal
