module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.WebFee

/-!
# Continuation of fees and slice totals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
variable {F : Family D} {z : Vec I}

theorem Family.quote_pair (F : Family D) (p : Label D I) {v : Vec I}
    (a : v p.i = z p.i) (b : v p.j = z p.j) (c) :
    F.quote v [p] c = F.quote z [p] c := by
  by_cases d : p.i = p.j
  · rw [F.quote_self p d,F.quote_self p d,a]
  let e := emb p.i p.j d
  let q := Label.edge (I := Two) 0 1 (by decide) p.f (p.test.mono (subset_univ _))
  let y := z.along e
  have h (k) : v (e k) = y k := by
    rcases two (by decide : (0:Two) ≠ 1) k with rfl|rfl
    · exact a
    · exact b
  exact (F.quote_pad y [q] c v e h).trans (F.quote_pad y [q] c z e (fun _ => rfl)).symm

omit [Fintype I] in
theorem Tie.omit_vertex (t : Tie F z) {i j} (h : ¬isPair t.x t.y i j) :
    (i ≠ t.x ∧ j ≠ t.x) ∨ (i ≠ t.y ∧ j ≠ t.y) := by
  have := t.d
  unfold isPair at h
  grind

namespace Web.Good

variable {W : Web F z} (g : W.Good) (t : Tie F z)
variable {p : Label D I} {r : ℝ}

include g

theorem omit_x (h : 1 ≤ r) (i : p.i ≠ t.x) (j : p.j ≠ t.x) (c) :
    W.fee t r p c = W.fee t 1 p c := by
  obtain ⟨a,ha⟩ := nonempty_Ioo.mpr (by norm_num : (0:ℝ) < 1)
  refine g.persist t ha ?_ h
  have e : W.pay t a p c = W.pay t 1 p c :=
    ((g.short t ha).echo p c).trans
      ((F.quote_pair p (z.agree _ _ ha.1 _ i) (z.agree _ _ ha.1 _ j) c).trans
        ((g.base t).echo p c).symm)
  rw [pay_eq,pay_eq] at e
  linarith

theorem passive (h : 1 ≤ r) (d : ¬isPair t.x t.y p.i p.j) (c) :
    W.fee t r p c = W.fee t 1 p c := by
  rcases t.omit_vertex d with ⟨i,j⟩|⟨i,j⟩
  · exact g.omit_x t h i j _
  rw [← g.swap_fee t h,← g.swap_fee t le_rfl]
  exact g.omit_x t.swap h i j _

theorem self (h : 1 ≤ r) (d : p.i = p.j) :
    Costs (W.act t r p) (z p.i * Family.depth p) ∧
    (W.act t r p).TightAt (W.here t r) (z p.i * Family.depth p) := by
  have hp := one_pos.trans_le h
  rw [← locked_iff ((g.valid t hp).stationary p)]
  have k := (locked_iff ((g.base t).stationary p)).mpr ((g.base t).self d)
  have x := t.d
  exact fun c => (g.passive t h (by unfold isPair; grind) c).trans (k c)

theorem slip_lock (h : 1 ≤ r) {c} (hc : 0 ≤ c) :
    Locked (W.here t r) (W.act t r (t.slip c)) (r*c) := by
  refine .mk (g.shift t h hc) (fun b hb => ?_)
  obtain ⟨a,ha⟩ := nonempty_Ioo.mpr (by norm_num : (0:ℝ) < 1)
  have k := (g.short t ha).lock (t.spec hc) b
  have l := (g.base t).lock (t.spec hc) b
  have cb : c ≤ b := (le_mul_of_one_le_left hc h).trans hb
  simp only [slicePrice, Tie.i, Tie.j, Real.exp_zero,one_mul,Vec.set_eq,
    z.agree _ _ ha.1 _ t.d.symm,t.yj,min_eq_left ha.2.le,
    min_eq_right ((mul_le_of_le_one_left hc ha.2.le).trans cb)] at k
  simp only [slicePrice,Tie.i,Tie.j,t.xi,t.yj,Real.exp_zero,one_mul,min_self,min_eq_right cb] at l
  have e := (g.roof t (t.slip c) b).slope ha.1 ha.2 h
  unfold Web.fee at e
  rw [l,k] at e
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr ha.2)).mp
  linarith only [e]

theorem locked_swap (h : 1 ≤ r) {b}
    (k : Locked (W.here t.swap r) (W.act t.swap r p) b) :
    Locked (W.here t r) (W.act t r p) b :=
  fun c => (g.swap_fee t h p c).symm.trans (k c)

variable {c u : ℝ}

theorem slice_fixed (h : 1 ≤ r) (s : Slab p u c)
    {a} (ha : a ∈ Ioo (0:ℝ) 1)
    (e : slicePrice (z.set t.x a ha.1) p.i p.j u = slicePrice z p.i p.j u) :
    Locked (W.here t r) (W.act t r p) (slicePrice z p.i p.j u*c) := by
  intro b
  have k := (g.short t ha).lock s b
  have l := (g.base t).lock s b
  rw [e] at k
  exact (g.persist t (p := p) (c := b) ha (k.trans l.symm) h).trans l

theorem slice_moving (h : 1 ≤ r) (s : Slab p u c) (n : u ≠ 0)
    (i : p.i = t.x) (j : p.j = t.y) :
    Locked (W.here t r) (W.act t r p) (slicePrice z p.i p.j u*c) := by
  rcases n.lt_or_gt with k | k
  · obtain ⟨a,l,m⟩ := exists_between (Real.exp_lt_one_iff.mpr k)
    have d := (Real.exp_pos u).trans l
    apply g.slice_fixed t h s ⟨d,m⟩
    rw [slicePrice,slicePrice,i,j,t.xi,t.yj,Vec.set_eq,z.agree _ _ d _ t.d.symm,
      t.yj,mul_one,min_eq_right l.le,min_eq_right (l.trans m).le]
  · have q := Real.one_lt_exp_iff.mpr k
    have pos := Real.exp_pos u
    obtain ⟨a,l,m⟩ := exists_between ((div_lt_one pos).mpr q)
    have d := (one_div_pos.mpr pos).trans l
    apply g.locked_swap t h
    apply g.slice_fixed t.swap h s ⟨d,m⟩
    rw [slicePrice,slicePrice,i,j,Tie.swap_x,t.xi,t.yj,Vec.set_eq,z.agree _ _ d _ t.d,
      t.xi,mul_one,min_eq_left ((div_lt_iff₀' pos).mp l).le,min_eq_left q.le]

theorem lock (h : 1 ≤ r) (s : Slab p u c) :
    Locked (W.here t r) (W.act t r p)
      (plusPrice z (branchExtra t.x t.y r) p.i p.j u*c) := by
  classical
  by_cases d : isPair t.x t.y p.i p.j
  · by_cases n : u = 0
    · subst u
      have xi : z p.i = 1 := d.elim (fun k => by rw [k.1,t.xi]) (fun k => by rw [k.1,t.yj])
      have xj : z p.j = 1 := d.elim (fun k => by rw [k.2,t.yj]) (fun k => by rw [k.2,t.xi])
      simp only [plusPrice,slicePrice,xi,xj,Real.exp_zero,one_mul,min_self,
        ite_true,branchExtra,ite_eq_left d,add_sub_cancel]
      rcases d with ⟨i,j⟩ | ⟨i,j⟩
      · rw [s.unique (t.spec s.nn) i j]
        exact g.slip_lock t h s.nn
      rw [s.unique (t.swap.spec s.nn) i j]
      exact g.locked_swap t h (g.slip_lock t.swap h s.nn)
    rw [plusPrice,ite_eq_right n,add_zero]
    rcases d with ⟨i,j⟩ | ⟨i,j⟩
    · exact g.slice_moving t h s n i j
    exact g.locked_swap t h (g.slice_moving t.swap h s n i j)
  · simp only [plusPrice,branchExtra,ite_eq_right d,ite_self,add_zero]
    exact fun b => (g.passive t h d b).trans ((g.base t).lock s b)

end Web.Good
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
