module

public import OAI.NumberTheory.ShaFiniteness.Flags.Levels
public import OAI.NumberTheory.ShaFiniteness.Terminal.Stage
public import OAI.NumberTheory.ShaFiniteness.Terminal.Short

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Terminal
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u

variable [FlagTheory.{u}]
variable {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M] {m : Meter (F L)}
variable {moves : Moves n k} {d : ℝ} {S H : F L}

lemma act_trim (m : Meter (F L)) (g : Gate) (a x : F L) :
    m.act g (trim a x) = trim (m.act g a) (m.act g x) := by
  have h := (m.action g).embed
  unfold trim Meter.act gateAct
  rw [h.push_sup, h.push_inf, h.toPush.push_shift, h.toPush.push_shift]

namespace Projection
variable (p : Projection m moves M d)

lemma dist_le (x y : F L) : dist (p.showFlag x) (p.showFlag y) ≤ √d * dist x y := by
  simpa only [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using
    (p.grade.toPush.lipschitz_push (Y := F M)).dist_le_mul x y

lemma matched (step : Step n k) (b : Bool) {x y}
    (h : ∀ g ∈ moves step b, m.act g x = y) :
    (p.link step b).Match (p.showFlag x) (p.showFlag y) := by
  intro t
  rw [p.grade.toPush.cut_push, p.grade.toPush.cut_push]
  exact p.free step b (fun g hg => by rw [← h g hg]; exact ((m.action g).toPush.cut_push ..).symm)


end Projection

namespace Schedule
variable (s : Schedule m moves S) (p : Projection m moves M d)

abbrev C (j i) := trim (s.A j) (s.D j i)

lemma step_C (j i b g) (hg : g ∈ moves (j,i) b) :
    m.act g (s.C j (side i b)) = s.C j i.castSucc := by
  rw [C, act_trim, s.step_A j i b g hg, s.step_D j i b g hg]

lemma short (j i b) :
    (p.link (j,i) b).Short
      (shift (p.showFlag (s.A j)) (-cutoff)) (shift (p.showFlag (s.A j)) (-cutoff))
      (p.showFlag (s.C j (side i b))) (p.showFlag (s.C j i.castSucc)) width := by
  have h (a) : p.showFlag (s.C j a) ∈ Icc (shift (p.showFlag (s.A j)) (-cutoff))
      (shift (shift (p.showFlag (s.A j)) (-cutoff)) width) := by
    rw [shift_shift, show -cutoff + width = cutoff by unfold width; ring,
      Projection.showFlag, pushF, ← p.grade.toPush.push_shift, ← p.grade.toPush.push_shift]
    exact ⟨p.grade.toPush.push_mono le_sup_right, p.grade.toPush.push_mono
      (sup_le inf_le_right (monotone_shift _ (by linarith [cutoff_pos])))⟩
  exact ⟨width_pos.le, (p.matched _ b (s.step_A j i b)).shift _,
    p.matched _ b (s.step_C j i b), h _, h _⟩


lemma step_bound (invariant : Invariant m moves H) {x y : F M}
    (hx : SimpleOn p.dom x) (hy : SimpleOn p.dom y)
    {r} (gap : dist x (p.showFlag H) ≤ r) (j : Fin n) (i : Fin k) :
    pair x (p.showFlag (s.D j i.castSucc)) - pair x (p.showFlag (s.D j i.succ)) ≤
      width * (∑ b, (p.link (j,i) b).cost x y) + 2 * (r * √d * tail) := by
  have change_trim : pair x (p.showFlag (s.C j i.castSucc)) - pair x (p.showFlag (s.C j i.succ)) ≤
      width * ∑ b, (p.link (j,i) b).cost x y := by
    have f := (abs_le.mp ((s.short p j i false).bound hx hy)).2
    have t := (abs_le.mp ((s.short p j i true).bound hx hy)).1
    rw [side_false] at f
    rw [side_true] at t
    rw [Fintype.sum_bool]
    linarith
  have four (a) :
      |cross x (p.showFlag H) (p.showFlag (s.D j a)) (p.showFlag (s.C j a))| ≤ r * √d * tail := by
    rw [mul_assoc]
    exact (abs_cross_le ..).trans (mul_le_mul gap ((p.dist_le ..).trans
      (mul_le_mul_of_nonneg_left (s.tail_le j a) (Real.sqrt_nonneg d)))
      dist_nonneg (dist_nonneg.trans gap))
  obtain ⟨g,hg⟩ := s.exists_move j i true
  have gate (z) :
      pair (p.showFlag (m.act g H)) (p.showFlag (m.act g z)) =
        pair (p.showFlag H) (p.showFlag z) := p.gate ..

  rw [invariant _ _ _ hg] at gate
  have gD := gate (s.D j (side i true))
  have gC := gate (s.C j (side i true))
  rw [s.step_D j i true g hg, side_true] at gD
  rw [s.step_C j i true g hg, side_true] at gC
  have f := (abs_le.mp (four i.castSucc)).2
  have t := (abs_le.mp (four i.succ)).1
  rw [cross_eq, gC, gD] at f
  rw [cross_eq] at t
  linarith only [f,t,change_trim]

variable {p}

theorem carries_bound (invariant : Invariant m moves H)
    {r value} (h : p.Carries S (p.showFlag H) r value) :
    value ≤ pair (p.showFlag H) (p.showFlag (s.T (Fin.last n))) -
      pair (p.showFlag H) (p.showFlag (s.T 0)) +
      n * k * (2 * (r * √d * tail)) + r * √d * √n := by
  obtain ⟨x,y,hx,hy,gap,credit⟩ := h
  let f z := pair x (p.showFlag z)
  let bill step := ∑ b, (p.link step b).cost x (y step)

  let err := 2 * (r * √d * tail)
  have block (j : Fin n) :
      f (s.T j.castSucc) - f (s.T j.succ) ≤ width * (∑ i, bill (j,i)) + k * err - f S := by
    have a : f (s.D j 0) - f (s.D j (Fin.last k)) ≤ width * (∑ i, bill (j,i)) + k * err := by
      rw [← sum_steps (fun i => f (s.D j i)), show (k : ℝ) * err = ∑ _ : Fin k, err by simp,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => s.step_bound p invariant hx (hy _) gap j i
    have b : f (s.D j (Fin.last k)) + f S ≤ f (s.T j.succ) := by
      rw [← s.renew j]
      unfold f Projection.showFlag
      rw [p.add (s.ch_D _ _) s.ch_S, pair_comm, pair_comm x _, pair_comm x _]
      exact pair_cadd ..
    rw [s.start] at a
    linarith only [a,b]
  have total : f (s.T 0) - f (s.T (Fin.last n)) ≤
      width * (∑ step, bill step) + n * (k * err) - n * f S := by
    have a := Finset.sum_le_sum (s := Finset.univ) (fun j _ => block j)
    rw [sum_steps (fun j => f (s.T j)), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum] at a
    rw [Fintype.sum_prod_type]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using a

  have four : cross x (p.showFlag H) (p.showFlag (s.T (Fin.last n)))
      (p.showFlag (s.T 0)) ≤ r * √d * √n := by
    rw [mul_assoc]
    exact (cross_le ..).trans (mul_le_mul gap ((p.dist_le ..).trans
      (mul_le_mul_of_nonneg_left s.span (Real.sqrt_nonneg d)))
      dist_nonneg (dist_nonneg.trans gap))
  rw [cross_eq] at four
  dsimp only [f, err] at total
  apply credit.trans
  change n * pair x (p.showFlag S) - width * ∑ step, bill step ≤ _
  linarith only [four,total]

end Schedule
end Terminal
end OAI.NumberTheory.ShaFiniteness
