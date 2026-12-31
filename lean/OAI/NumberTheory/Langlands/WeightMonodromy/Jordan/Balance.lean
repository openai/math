module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Tube
import Mathlib.Tactic.LinearCombination

/-!
# Saturation for a balance inequality

This is an abstract calculation needed for the Jordan return.

`p` is a bounded positive prefix point, `back` the negative full point,
and there are rows such that the total pairing is nonpositive. Define the
saturated states as below. Then the pairing with `p` is affine on them;
we can translate by multiples of `p`. This commutes with taking a scaled
barycenter.

The saturated states also work well with grading, as long as all relevant
points are copied.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Analysis.Langlands

/-- Balance data, including the inequality. -/
structure Fence (T : Tube) (I : Type*) [Fintype I] where
  p : Pt T
  back : Pt T
  row : I → Pt T
  bd : Bd p
  balance (x) : Bd x → x ⬝ p + x ⬝ back + ∑ i, x ⬝ row i ≤ 0

variable {T S : Tube} {I J : Type*} [Fintype I] [Fintype J]

namespace Fence

structure Sat (F : Fence T I) (x : Pt T) : Prop where
  bd : Bd x
  face : 0 ≤ x ⬝ F.p + x ⬝ F.back
  rows (i) : 0 ≤ x ⬝ F.row i

variable {F : Fence T I} {x y : Pt T}

theorem Sat.eq (hx : F.Sat x) : x ⬝ F.p + x ⬝ F.back = 0 :=
  le_antisymm
    ((le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hx.rows i))).trans
      (F.balance x hx.bd)) hx.face

theorem Sat.add (hx : F.Sat x) (hy : F.Sat y) : F.Sat (x + y) := by
  refine ⟨hx.bd.add hy.bd, ?_, fun i =>
    (add_nonneg (hx.rows i) (hy.rows i)).trans (add_pr ..)⟩
  linear_combination hx.face + hy.face + add_pr x y F.p + add_pr x y F.back

theorem Sat.smul (hx : F.Sat x) (m : ℕ) : F.Sat (m • x) := by
  refine ⟨hx.bd.smul _, ?_, ?_⟩
  · rw [smul_pr, smul_pr, ← mul_add]
    exact mul_nonneg (by positivity) hx.face
  · intro i
    rw [smul_pr]
    exact mul_nonneg (by positivity) (hx.rows i)

theorem sat_bary {f : J → Pt T} (h : ∀ j, F.Sat (f j)) : F.Sat (bary f) := by
  refine ⟨bd_bary (fun j => (h j).bd), ?_, fun i =>
    (Finset.sum_nonneg fun j _ => (h j).rows i).trans (bary_pr ..)⟩
  refine le_trans ?_ (add_le_add (bary_pr ..) (bary_pr ..))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun j _ => (h j).face

structure Copy (F : Fence T I) (g : Beam T S) (G : Fence S I) : Prop where
  p : Near (g F.p) G.p
  back : Near (g F.back) G.back
  row (i) : Near (g (F.row i)) (G.row i)

variable {g : Beam T S} {G : Fence S I}

theorem Sat.map (hx : F.Sat x) (h : F.Copy g G) : G.Sat (g x) where
  bd := hx.bd.map g
  face := hx.face.trans (add_le_add (g.gain_to hx.bd h.p) (g.gain_to hx.bd h.back))
  rows i := (hx.rows i).trans (g.gain_to hx.bd (h.row i))

/-! Affinity. -/

theorem Sat.add_eq (hx : F.Sat x) (hy : F.Sat y) :
    (x + y) ⬝ F.p = x ⬝ F.p + y ⬝ F.p := by
  refine le_antisymm ?_ (add_pr ..)
  linear_combination (hx.add hy).eq + add_pr x y F.back - hx.eq - hy.eq

theorem sat_bary_eq {f : J → Pt T} (h : ∀ j, F.Sat (f j)) :
    bary f ⬝ F.p = ∑ j, f j ⬝ F.p := by
  refine le_antisymm ?_ (bary_pr ..)
  have : 0 ≤ ∑ j, f j ⬝ F.p + ∑ j, f j ⬝ F.back := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun j _ => (h j).face
  linear_combination (sat_bary h).eq + bary_pr f F.back + this

theorem Sat.map_eq (hx : F.Sat x) (h : F.Copy g G) : g x ⬝ G.p = x ⬝ F.p := by
  refine le_antisymm ?_ (g.gain_to hx.bd h.p)
  linear_combination (hx.map h).eq + g.gain_to hx.bd h.back - hx.eq

theorem Sat.add_eq_smul (hx : F.Sat x) (hy : F.Sat y) (m : ℕ) :
    (x + y) ⬝ m • F.p = x ⬝ m • F.p + y ⬝ m • F.p := by
  simp only [pr_smul, hx.add_eq hy, mul_add]

theorem Sat.translated_pr (hx : F.Sat x) (hy : F.Sat y) (m : ℕ) :
    (x + m • F.p) ⬝ y = x ⬝ y + m • F.p ⬝ y :=
  pr_exchange hx.bd hy.bd (F.bd.smul _) (hx.add_eq_smul hy m)

theorem Sat.translate_add (hx : F.Sat x) (hy : F.Sat y) (m : ℕ) :
    Near (x + y + m • F.p) (x + m • F.p + y) :=
  near_exchange (hx.add_eq_smul hy m)

theorem Sat.translate_map (hx : F.Sat x) (h : F.Copy g G) (m : ℕ) :
    Near (g (x + m • F.p)) (g x + m • G.p) := by
  have n := (g.near_smul F.p m).trans (h.p.smul m)
  refine (g.near_add ?_).trans (.add .rfl n)
  rw [n.pr' (hx.bd.map g), pr_smul, pr_smul, hx.map_eq h]

theorem translate_bary {f : J → Pt T} (h : ∀ j, F.Sat (f j))
    (hp : F.Sat F.p) (m : ℕ) :
    Near (bary (fun j => f j + m • F.p))
      (bary f + (Fintype.card J * m) • F.p) := by
  let u := m • F.p
  let v := (Fintype.card J * m) • F.p
  let g j := f j + u
  let a := bary g
  let b := bary f + v
  have many (z) : v ⬝ z = ∑ _j : J, u ⬝ z := by
    simp [v, u, mul_assoc]
  have ha : F.Sat a := sat_bary fun j => (h j).add (hp.smul _)
  rw [near_iff, two_mul]
  change a ⬝ a + b ⬝ b ≤ a ⬝ b + a ⬝ b
  apply add_le_add
  · calc a ⬝ a = ∑ j, g j ⬝ a := (bary_self g).symm
         _ = ∑ j, f j ⬝ a + v ⬝ a := by
           rw [many, ← Finset.sum_add_distrib]
           exact Finset.sum_congr rfl (fun j _ => (h j).translated_pr ha m)
         _ ≤ b ⬝ a := (add_le_add (bary_pr ..) le_rfl).trans (add_pr ..)
         _ = a ⬝ b := pr_comm ..
  · have bound z : ∑ j, f j ⬝ z + v ⬝ z ≤ a ⬝ z := by
      rw [many, ← Finset.sum_add_distrib]
      exact (Finset.sum_le_sum (fun j _ => add_pr (f j) u z)).trans (bary_pr g z)
    have aff : bary f ⬝ v = ∑ j, f j ⬝ v := by
      simp only [v, pr_smul, sat_bary_eq h, Finset.mul_sum]
    unfold b
    rw [add_self_pr]
    linear_combination bound (bary f) + bound v + pr_add a (bary f) v - bary_self f +
      pr_comm (bary f) v + aff

/-- Opposition gives an easy saturation bound. -/
def opp (p back : Pt T) (hp : Bd p) (h : Near (p + back) 0) :
    Fence T (Fin 0) where
  p := p
  back := back
  row := Fin.elim0
  bd := hp
  balance x hx := by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact (pr_add ..).trans_eq ((h.pr' hx).trans (pr_zero _))

end Fence

/-! ## Conservation of pairing

Compare the gain in pairing under grading, using a biased state
and two ways of obtaining a total. -/

namespace Beam

variable (g : Beam T S)

def delta (x y : Pt T) : H := g x ⬝ g y - x ⬝ y

theorem delta_nonneg (x y : Pt T) : 0 ≤ g.delta x y := sub_nonneg.mpr (g.gain ..)

theorem delta_smul {x : Pt T} (hx : Bd x) (y : Pt T) (m : ℕ) :
    g.delta x (m • y) = m * g.delta x y := by
  rw [delta, (g.near_smul y m).pr' (hx.map g), pr_smul, pr_smul, ← mul_sub, delta]

private theorem pr_gsum (x y : Pt T) :
    g x ⬝ g (x + y) ≤ x ⬝ x + g x ⬝ g y := by
  have top := pr_diag (g x + g y) (g (x + y))
  rw [add_self_pr, g.diag, g.diag, g.diag, add_self_pr] at top
  linear_combination top / 2 + add_pr (g x) (g y) (g (x + y)) + g.gain y (x + y) +
    pr_add y x y + pr_comm x y

/-- Compare gains of two legs using a common total. -/
theorem delta_le {x b d : Pt T}
    (hz : Bd (x + b))
    (eqn : Near (x + b + d) (x + d + b))
    (pres : g (x + d) ⬝ g b = (x + d) ⬝ b) :
    g.delta (x + b) b ≤ g.delta (x + b) d := by
  let z := x + b
  change g.delta z b ≤ g.delta z d
  have top := g.pr_gsum z d
  have h : Near (g (z + d)) (g (x + d) + g b) :=
    (eqn.map g).trans (g.near_add pres)
  change Bd z at hz
  rw [h.pr' (hz.map g)] at top
  have aux : z ⬝ z ≤ z ⬝ x + z ⬝ b := by
    unfold z
    rw [add_self_pr]
    linear_combination add_pr x b x + add_pr x b b + pr_comm x b
  unfold delta
  linear_combination top + pr_add (g z) (g (x + d)) (g b) + g.gain z (x + d) +
    pr_add z x d + aux

/-- The biased conservation argument, for use at both scales.

Start with balance at the source. There `c` is the initial state,
saturated. The prefix direction `p` is useful for translations.
The choice `z = c + m • q` adds a large bias in a direction `q` (the fee).
A recovered balance inequality at destination (`loss`) will have
cost `k` times gain in pairing with `q`. But the large bias bounds
`m` times this gain by `r` times the gain with `p`, for `r` the
translation amount. This last bound requires that `c + r • p` is
already known to have its pairing with `q` preserved.
-/
theorem conserve {F : Fence T I} {c q z : Pt T}
    (hc : F.Sat c) (hq : F.Sat q)
    {p' back' q' : Pt S}
    (p : Near (g F.p) p') (back : Near (g F.back) back') (qnear : Near (g q) q')
    (m r k : ℕ) (bias : r * k < m)
    (zeq : z = c + m • q)
    (pres : g (c + r • F.p) ⬝ q' = (c + r • F.p) ⬝ q)
    (loss : g z ⬝ p' + g z ⬝ back' ≤ k * (g z ⬝ q' - z ⬝ q)) :
    g z ⬝ p' = z ⬝ F.p ∧
    g z ⬝ q' = z ⬝ q ∧
    Near (g z + r • p') (g (c + r • F.p) + m • q') := by
  have hz : F.Sat z := zeq ▸ hc.add (hq.smul m)
  rw [← qnear.pr' ((hc.bd.add (F.bd.smul _)).map g)] at pres
  have hd : g.delta (c + r • F.p) (m • q) = 0 := by
    rw [g.delta_smul (hc.bd.add (F.bd.smul _)), delta, pres, sub_self, mul_zero]
  have switch := hc.translate_add (hq.smul m) r
  have pay : m * g.delta z q ≤ r * g.delta z F.p := by
    rw [← g.delta_smul hz.bd, ← g.delta_smul hz.bd]
    subst z
    exact g.delta_le hz.bd switch (sub_eq_zero.mp hd)
  have lim : g.delta z F.p ≤ k * g.delta z q := by
    rw [← p.pr' (hz.bd.map g), ← qnear.pr' (hz.bd.map g)] at loss
    unfold delta
    linear_combination loss + g.gain_to hz.bd back - hz.eq
  have qzero : g.delta z q = 0 := by
    by_contra nq
    have cyc := calc
      (m : H) * g.delta z q ≤ (r : H) * (k * g.delta z q) :=
        pay.trans (mul_le_mul_of_nonneg_left lim (by positivity))
      _ < m * g.delta z q := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast bias)
          (lt_of_le_of_ne (g.delta_nonneg ..) (Ne.symm nq))
    exact lt_irrefl _ cyc
  rw [qzero, mul_zero] at lim
  have pzero := le_antisymm lim (g.delta_nonneg ..)
  refine ⟨?_, ?_, ?_⟩
  · rw [← p.pr' (hz.bd.map g)]
    exact sub_eq_zero.mp pzero
  · rw [← qnear.pr' (hz.bd.map g)]
    exact sub_eq_zero.mp qzero
  have hd' : g.delta z (r • F.p) = 0 := by
    rw [g.delta_smul hz.bd, pzero, mul_zero]
  have left : Near (g (z + r • F.p)) (g z + r • p') :=
    (g.near_add (sub_eq_zero.mp hd')).trans
      (.add .rfl ((g.near_smul _ _).trans (p.smul _)))
  refine left.symm.trans ?_
  rw [zeq]
  exact (switch.map g).trans ((g.near_add (sub_eq_zero.mp hd)).trans
    (.add .rfl ((g.near_smul _ _).trans (qnear.smul _))))

end Beam

namespace Fence

/-- Opposite construction (on the small scale). The `f` are low negative
scores. Their sum saturates with respect to the high frame.

* `norm` comes from the equality of total low entropies with that of
  the prefix.
* `balance` here is from the *low* frame. -/
theorem bary_opposite {F : Fence T I} {f : J → Pt T} (h : ∀ j, F.Sat (f j))
    (norm : ∑ j, f j ⬝ F.p = -(F.p ⬝ F.p))
    (balance : ∀ x, Bd x → (∑ j, f j ⬝ x) + x ⬝ F.p ≤ 0) :
    Near (bary f + F.p) 0 := by
  have lim := balance _ (sat_bary h).bd
  rw [bary_self] at lim
  rw [near_iff, pr_zero, pr_zero, add_zero, mul_zero, add_self_pr]
  linear_combination lim + sat_bary_eq h + norm

end Fence

/-- A polarization estimate (also useful for rank bounds). -/
theorem pr_add_le (x y z : Pt T) :
    2 * (x ⬝ (y + z) - x ⬝ z) ≤ x ⬝ x + y ⬝ y := by
  unfold pr
  rw [two_mul, ← map_sub, ← map_add, ← map_add]
  apply sn_mono
  intro i
  simp only [Pi.add_apply, Pi.sub_apply, add_run, pairing_self]
  generalize x.run i = u; generalize y.run i = v; generalize z.run i = w
  rw [pairing_comm u, pairing_comm u w]
  have h : dist (coneAdd v w) w ≤ dist v 0 := by simpa using dist_coneAdd_le v w 0 w
  have h' := (le_abs_self _).trans ((abs_pairing_sub_le (coneAdd v w) w u).trans
    (mul_le_mul_of_nonneg_right h dist_nonneg))
  linear_combination 2 * h' + sq_nonneg (dist u 0 - dist v 0)

private theorem nonpos {x b : H} (fix : U.snap x = x) (hb : Limited b)
    (h : ∀ n : ℕ, n * x ≤ b) : x ≤ 0 := by
  by_contra! hx
  have hz : U.snap x = 0 := by
    obtain ⟨k, hk⟩ := limited_iff.mp hb
    rw [U.snap_eq_zero, infinitesimal_iff]
    intro n
    rw [abs_of_pos hx]
    by_contra! hn
    specialize h ((k + 1) * n)
    push_cast at h
    have k1 := calc (k : H) + 1
      _ ≤ ((k : H) + 1) * (n * x) := le_mul_of_one_le_right (by positivity) hn
      _ ≤ b := by rwa [← mul_assoc]
      _ ≤ k := (le_abs_self _).trans hk
    exact (lt_add_one _).not_ge k1
  exact hx.ne (hz.symm.trans fix)

theorem snap_pr (x y : Pt T) : U.snap (x ⬝ y) = x ⬝ y := U.snap_snap _

/-- Telescope off a bounded term (the prefix scoring cost). -/
theorem fee_telescope {x p : Pt T} (hx : Bd x) (hp : Bd p)
    (back q : Pt T) (row : I → Pt T) (k : ℕ)
    (step : ∀ n : ℕ, x ⬝ p + x ⬝ back + (∑ i, x ⬝ row i) + k * (x ⬝ (p + n • q))
      ≤ k * (x ⬝ (p + (n + 1) • q))) :
    x ⬝ p + x ⬝ back + (∑ i, x ⬝ row i) ≤ k * (x ⬝ q) := by
  rw [← sub_nonpos]
  apply nonpos (b := k * (x ⬝ x + p ⬝ p))
  · rw [← nsmul_eq_mul]
    simp only [map_sub, map_add, map_nsmul, map_sum, snap_pr]
  · exact (limited_natCast k).mul ((bd_iff.mp hx).add (bd_iff.mp hp))
  intro n
  have tel :
      n * (x ⬝ p + x ⬝ back + ∑ i, x ⬝ row i) + k * (x ⬝ p) ≤
      k * (x ⬝ (p + n • q)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linear_combination ih + step n
  have h := pr_add_le x p (n • q)
  rw [pr_smul] at h
  have h' := pr_nonneg (x + p)
  rw [add_self_pr] at h'
  linear_combination tel + (k : H) * h / 2 + (k : H) * h' / 2

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
