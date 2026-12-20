module

public import OAI.NumberTheory.ShaFiniteness.Terminal.Switch

/- Modified from ShaFiniteness.Terminal.Renew and Switch; see also credits in ShaFiniteness. -/

/-!
# Switching with a sharper tail

Repeat the last steps to the switching inequality of `ShaFiniteness.Terminal`,
parameterizing the bound on the trim tail. This lets us operate with a
larger number of steps by shrinking the signal (hence also its tail).
-/

public section

namespace OAI.NumberTheory.ShaFiniteness

namespace Terminal
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u

variable [FlagTheory.{u}]
variable {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M] {m : Meter (F L)}
variable {moves : Moves n k} {d : ℝ} {S H : F L}

open Filter Topology

namespace Schedule
variable (s : Schedule m moves S)
variable {τ : ℝ} (ht : ∀ j i, dist (s.D j i) (s.C j i) ≤ τ)
include ht
variable (p : Projection m moves M d)

lemma step_bound_of_tail (invariant : Invariant m moves H) {x y : F M}
    (hx : SimpleOn p.dom x) (hy : SimpleOn p.dom y)
    {r} (gap : dist x (p.showFlag H) ≤ r) (j : Fin n) (i : Fin k) :
    pair x (p.showFlag (s.D j i.castSucc)) - pair x (p.showFlag (s.D j i.succ)) ≤
      width * (∑ b, (p.link (j,i) b).cost x y) + 2 * (r * √d * τ) := by
  have change_trim : pair x (p.showFlag (s.C j i.castSucc)) - pair x (p.showFlag (s.C j i.succ)) ≤
      width * ∑ b, (p.link (j,i) b).cost x y := by
    have f := (abs_le.mp ((s.short p j i false).bound hx hy)).2
    have t := (abs_le.mp ((s.short p j i true).bound hx hy)).1
    rw [side_false] at f
    rw [side_true] at t
    rw [Fintype.sum_bool]
    linarith
  have four (a) :
      |cross x (p.showFlag H) (p.showFlag (s.D j a)) (p.showFlag (s.C j a))| ≤ r * √d * τ := by
    rw [mul_assoc]
    exact (abs_cross_le ..).trans (mul_le_mul gap ((p.dist_le ..).trans
      (mul_le_mul_of_nonneg_left (ht j a) (Real.sqrt_nonneg d)))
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

theorem carries_bound_of_tail (invariant : Invariant m moves H)
    {r value} (h : p.Carries S (p.showFlag H) r value) :
    value ≤ pair (p.showFlag H) (p.showFlag (s.T (Fin.last n))) -
      pair (p.showFlag H) (p.showFlag (s.T 0)) +
      n * k * (2 * (r * √d * τ)) + r * √d * √n := by
  obtain ⟨x,y,hx,hy,gap,credit⟩ := h
  let f z := pair x (p.showFlag z)
  let bill step := ∑ b, (p.link step b).cost x (y step)

  let err := 2 * (r * √d * τ)
  have block (j : Fin n) :
      f (s.T j.castSucc) - f (s.T j.succ) ≤ width * (∑ i, bill (j,i)) + k * err - f S := by
    have a : f (s.D j 0) - f (s.D j (Fin.last k)) ≤ width * (∑ i, bill (j,i)) + k * err := by
      rw [← sum_steps (fun i => f (s.D j i)), show (k : ℝ) * err = ∑ _ : Fin k, err by simp,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => s.step_bound_of_tail ht p invariant hx (hy _) gap j i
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

/-- Bound with radius rounded up to 3. -/
theorem won_bound_of_tail {f : Family m moves} {v : ℝ} {nearby : F L}
    (invariant : Invariant m moves H) (approx : dist nearby H ≤ 1)
    (win : f.Won S nearby v) :
    v ≤ s.gain H + n * k * (6 * τ) + 3 * √n := by
  have lim := (((f.pair_limit H (s.T (Fin.last n))).sub (f.pair_limit H (s.T 0))).add_const
    (f.d * (n * k * (6 * τ)))).add_const (f.d * (3 * √n))
  rw [← mul_sub, ← mul_add, ← mul_add] at lim
  apply le_of_mul_le_mul_left _ f.pos
  apply ge_of_tendsto lim
  filter_upwards [win _ (Real.sqrt_pos.mpr f.pos)] with q h

  have close := ((f.proj q).dist_le nearby H).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) approx)
  have a := s.carries_bound_of_tail ht invariant (r := 3 * √f.d) (h.change (by linarith) le_rfl)
  rw [mul_assoc 3 (√f.d) (√f.d), Real.mul_self_sqrt f.pos.le] at a
  linarith only [a]

variable {α : Type*}

/-- Detection bound from witnesses at good leaves and tree approximation of H.
Bad leaves only need symmetry and signal orthogonality (for convenience we
ask for this for all labels). -/
theorem switching_of_tail (leaf : α → F L) (good : α → Prop) [DecidablePred good]
    (leaf_invariant : ∀ a, Invariant m moves (leaf a)) (orthog : ∀ a, pair (leaf a) S = 0)
    (invariant : Invariant m moves H)
    (tree : Blend α) (approx : dist (tree.eval leaf) H ≤ 1)
    (many : 9 / 10 ≤ tree.avg (fun a => if good a then 1 else 0))
    {v : ℝ} (hv : 0 < v) (avail : Winnable m moves S leaf good v) :
    0.8 * v ≤ s.gain H + n * k * (6 * τ) + 3 * √n := by
  let indicator a := if good a then (1 : ℝ) else 0
  have key (t : Blend α) : ∃ req : Finset α, ∀ f : Family m moves,
      (∀ a ∈ req, good a → ∀ᶠ q in cofinite, (f.proj q).Won S (leaf a) v) →
        f.Won S (t.eval leaf) ((2 * t.avg indicator - 1) * v) := by
    induction t with

    | leaf a =>
      refine ⟨{a}, fun f h => Family.won_of_eventually ?_⟩
      by_cases ha : good a
      · norm_num [Blend.avg, indicator, ha]
        exact h a (by simp) ha
      · exact .of_forall fun q => (f.proj q).fallback f.pos (leaf_invariant a) (orthog a)
          (by simpa [Blend.avg, indicator, ha] using hv)
    | fork l r u hl hr =>
      obtain ⟨A,hA⟩ := hl
      obtain ⟨B,hB⟩ := hr
      classical
      refine ⟨A ∪ B, fun f h => ?_⟩
      rw [Blend.avg, Blend.eval]
      convert (hA f (fun a ha => h a (Finset.mem_union_left _ ha))).interpolate
        (hB f (fun a ha => h a (Finset.mem_union_right _ ha))) u using 1
      ring
  obtain ⟨req,hr⟩ := key tree
  obtain ⟨f,hf⟩ := avail req
  apply le_trans _ (s.won_bound_of_tail ht invariant approx (hr f hf))
  change 9 / 10 ≤ tree.avg indicator at many
  exact mul_le_mul_of_nonneg_right (by linarith) hv.le

end Schedule
end Terminal
end OAI.NumberTheory.ShaFiniteness
