module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.Family.SkyIndependent
public import OAI.NumberTheory.Langlands.Separation.GustLimit
public import OAI.NumberTheory.Langlands.Separation.Cloud
import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Slot width passes to the independent cloud
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

open scoped _root_.Topology NNReal ENNReal

open Score

variable {A : ℕ → Stage} {X : Obj A}

/-- The switch width inequality at the limit: an invariant score has L¹-spread
controlled by its distances to any score omitting a slot. -/
theorem gust {n : ℕ} {T : ℝ} (hT : 0 < T) {F : Flag X (n+1)} {H : Flag X n}
    (hF : F.L2) (hH : H.L2)
    (wind : ∀ i, 8 ≤ (A i).L ∧ gustChecks (A i).L (n+1) ⊆ (A i).checks (n+1))
    (fixed : ∀ g : ∀ i, Gate (A i).L (n+1),
      (∀ᶠ i in U.f, (A i).Request (g i)) → act g F = F)
    (hb : F.d2 (up (Fin.castAddEmb 1) H) ≤ 1) :
    (up (Fin.natAddEmb (n+1)) F).d1 (up (Fin.castAddEmb (n+1)) F) ≤
      gustC * √(n+1 : ℕ) * (T * F.d1 (up (Fin.castAddEmb 1) H) + 1/T^7) := by
  obtain ⟨f,p,pb⟩ := strong_some hF
  obtain ⟨h,q,qb⟩ := strong_some hH
  refine gust_bound (by omega) hT (MeasureTheory.integral_nonneg fun _ => abs_nonneg _) hb
    ((p.up_slots _).d1 (p.up_slots _)) (p.d1 (q.up_slots _)) (p.d2 (q.up_slots _))
    (fun ε he => ?_)
  filter_upwards [p.motion fixed he] with i hi
  refine gustOK hT (wind i).1 (pb i).l2 (qb i).l2
    (fun g hg => hi g (.inl ((wind i).2 hg))) (fun s => ?_)
  have e := hi _ (.inr ⟨s,rfl⟩)
  erw [moved2, shuffles_act] at e
  exact e

namespace Family

variable (P : Family X)

theorem d2_left (i j) : (P.flag (i+j)).d2 (P.left i j) = √(P.var j) := by
  have f := (P.left i j).realizes_fst (P.right i j)
  have g := (P.left i j).realizes_snd (P.right i j)
  have e : (P.right i j).pair (P.right i j) = P.var j := pair_up ..
  rw [← P.plus, (f.add g).d2 f, ← e, g.pair g]
  simp [sq]

def cloud (h : P.Independent) (v : P.var 1 = 1) : Cloud where
  μ n := (P.flag n).law
  prob _ := inferInstance
  lp := P.mem
  mean := P.mean_zero
  var n := by rw [← pair_self_eq_integral, ← var, P.variance, v, mul_one]
  add i j := by
    have f := (P.left i j).realizes_fst (P.right i j)
    have g := (P.left i j).realizes_snd (P.right i j)
    rw [← P.plus, (f.add g).law, law_pairGrid, h.pair]

open Cloud

private def out (r : ℝ) (n : ℕ) := (P.flag n).map _ (monotone_excess r)

variable (h : P.Independent) (v : P.var 1 = 1) (r : ℝ)

private theorem switch (n : ℕ) :
    (up (Fin.natAddEmb n) (P.out r n)).d1 (up (Fin.castAddEmb n) (P.out r n)) =
      (P.cloud h v).switch n r := by
  have f := ((P.left n n).realizes_fst (P.right n n)).map _ (monotone_excess r)
  have g := ((P.left n n).realizes_snd (P.right n n)).map _ (monotone_excess r)
  unfold left right up at f g
  rw [out, up, up, RankHom.mapScore_map, RankHom.mapScore_map, g.d1 f, law_pairGrid]
  change ∫ z, _ ∂((P.left n n).pairLaw (P.right n n)) = _
  rw [h.pair]
  exact MeasureTheory.integral_congr_ae (.of_forall fun _ => abs_sub_comm ..)

private theorem edge (n : ℕ) :
    (P.out r (n+1)).d1 (up (Fin.castAddEmb 1) (P.out r n)) = (P.cloud h v).edge (n+1) r := by
  have f := (P.left n 1).realizes_fst (P.right n 1)
  have g := (P.left n 1).realizes_snd (P.right n 1)
  rw [out, out, up, RankHom.mapScore_map, ← P.plus]
  exact ((f.add g).map _ (monotone_excess r) |>.d1 (f.map _ (monotone_excess r))).trans
    (by rw [law_pairGrid, h.pair]; rfl)

theorem width (wind : ∀ i, 8 ≤ (A i).L ∧ ∀ n, gustChecks (A i).L n ⊆ (A i).checks n) :
    (P.cloud h v).Width gustC := by
  rintro (_|n) hn T hT
  · omega
  rw [← switch, ← edge]
  let r : ℝ := (n+1 : ℕ)
  have hl : LipschitzWith 1 (excess r) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [Real.dist_eq] using excess_sub r x y
  have hp (m) : (P.out r m).L2 := (P.lp m).map_lipschitz _ hl
  refine gust hT (hp _) (hp _) (fun i => ⟨(wind i).1,(wind i).2 _⟩) ?_ ?_
  · intro g hg
    rw [out, act, RankHom.mapScore_map]
    exact congrArg (fun F => F.map _ (monotone_excess r)) (P.fixed _ _ hg)
  · rw [out, out, up, RankHom.mapScore_map]
    refine (d2_map_le (P.lp (n+1)) (P.lp_left n 1) (monotone_excess r) hl).trans ?_
    rw [d2_left, v]
    simp

end Family

end OAI.NumberTheory.Langlands.Separation.FlagSky
