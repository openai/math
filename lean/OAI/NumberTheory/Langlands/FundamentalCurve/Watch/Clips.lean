module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.Screen
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.RawPP.Length.Mono.CostBound

/-!
# Approximate traps

Variant of `Screen`: not sandwiched between neighboring depths,
but close in rank-distance.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Watch
open Filter Topology

variable {C : Ac.{0}} {S T : Screen C} {X : C} {m : C → ℝ}

def Clips (S T : Screen C) (m : C → ℝ) : Prop :=
  ∀ (a : ℝ) {ε : ℝ}, 0 < ε →
    ∃ (F : AF C C) (r : ℝ), 0 < r ∧ Nonempty (Amp S F r) ∧ Nonempty (Amp T F r) ∧
      ∀ X, ∃ (Y : C) (f : Mor Y (F X)),
        S.S.len.dist (S.mark (F X) a) (S.S.map f ⊤) ≤ r * ε * m X ∧
        T.S.len.dist (T.mark (F X) a) (T.S.map f ⊤) ≤ r * ε * m X

private def cut (a : ℝ) {F : AF C C} {Y : C → C} (f : ∀ X, Mor (Y X) (F X))
    (t : TestTerm X) : TestTerm (F X) :=
  replace F (fun i => if i = a then .map (f _) .top else .var i) t

private theorem error {a r ε : ℝ} {F : AF C C} (A : Amp S F r)
    {Y : C → C} {f : ∀ X, Mor (Y X) (F X)}
    (e : ∀ X, S.S.len.dist (S.mark (F X) a) (S.S.map (f X) ⊤) ≤ r * ε * m X)
    (s : Finset ℝ) (t : TestTerm X) :
    |r * S.score (insert a s) t - S.score s (cut a f t)| ≤
      r * ε * t.cost (fun {X} _ => m X) := by
  rw [Screen.score,Screen.score,← A.scale,eval_hom,cut,eval_replace]
  rw [← RankPP.rk_eq, ← RankPP.rk_eq]
  refine (abs_rk_sub_le_rdist ..).trans ?_
  rw [rdist_eq]
  refine ((S.S.pull F).mono.dist_eval t ..).trans ?_
  rw [← t.cost_post ((r * ε) * ·) (mul_zero _) (mul_add _)]
  refine t.cost_mono ?_
  intro X i
  by_cases h : i = a
  · simp [h,Screen.finiteMark,A.mark]
    exact e X
  simp only [Screen.finiteMark,Finset.mem_insert,h,false_or,↓reduceIte,PPTerm.eval]
  have k := (S.S.mono.dist_nonneg ..).trans (e X)
  split
  · rw [A.mark,RawPP.Length.dist_self]; exact k
  · rw [A.hom.app_top,RawPP.Length.dist_self]; exact k

theorem Clips.score [RangeAPI] (h : Clips S T m) {c : ℝ}
    (ha : ∀ a : Arrow C, a.len S.S = c * a.len T.S) (s : Finset ℝ) (t : TestTerm X) :
    S.score s t = c * T.score s t := by
  induction s using Finset.induction_on generalizing X with
  | empty =>
    rw [S.score_empty,T.score_empty]
    obtain ⟨p,q,e⟩ := RangeAPI.formula
      (replace (.id C) (W := fun _ => Empty) (fun _ => .top) t)
    rw [e,e,ha,ha,mul_sub]
  | @insert a s _ ih =>
    let d := t.cost (fun {X} _ => m X)
    have k : Tendsto (fun ε => ε*d + |c| * (ε*d)) (𝓝[>] 0) (𝓝 0) := by
      have e := tendsto_nhdsWithin_of_tendsto_nhds
        (a := 0) (s := Set.Ioi (0:ℝ)) (tendsto_id.mul_const d)
      simpa using e.add (e.const_mul |c|)
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    refine ge_of_tendsto k ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨F,r,hr,⟨A⟩,⟨B⟩,e⟩ := h a hε
    choose Y f mS mT using e
    refine le_of_mul_le_mul_left ?_ hr
    rw [← abs_of_pos hr,← abs_mul,abs_of_pos hr,mul_add,mul_left_comm r |c|,
      ← mul_assoc r]
    refine le_trans ?_ (add_le_add (error A mS s t)
      (mul_le_mul_of_nonneg_left (error B mT s t) (abs_nonneg _)))
    rw [ih,← abs_mul,mul_sub,mul_sub,mul_left_comm r c]
    exact (abs_sub_le _ _ _).trans_eq (congrArg (_ + ·) (abs_sub_comm ..))

theorem Clips.see [RangeAPI] (h : Clips S T m) {c : ℝ}
    (ha : ∀ a : Arrow C, a.len S.S = c * a.len T.S) (t : TestTerm X) :
    S.S.len (S.see t) = c * T.S.len (T.see t) :=
  tendsto_nhds_unique ((S.tendsto_score t).congr (fun s => h.score ha s t))
    ((T.tendsto_score t).const_mul c)

end OAI.NumberTheory.Langlands.FundamentalCurve.Watch
