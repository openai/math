module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Unlock

/-!
# Uniformity in flags
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Slide Filter Topology

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
  {K : Kite M ι L} {n : ℕ}
variable {G F : FlagChain L n} {C : ∀ i, G.Cell i} {J : ∀ i, F.Cell i}
variable {p q : Price n} {i : Fin n} {A B R η δ ε l : ℝ}
variable {x : M.Probe ι} {Y : M.Sq ι}

private lemma meetRank (u v a b : L) :
    |rk (u ⊓ a) - rk (v ⊓ b)| ≤ rdist u v + rdist a b :=
  (abs_rk_sub_le_rdist ..).trans ((le_add_of_nonneg_left (rdist_nonneg ..)).trans
    (rdist_sup_add_rdist_inf ..))

/- Uniform proximity for all horizontal and vertical calls. -/
namespace Kite

structure Spot (K : Kite M ι L) (G : FlagChain L n) (C : ∀ i, G.Cell i)
    (F : FlagChain L n) (J : ∀ i, F.Cell i) (Y : M.Sq ι) (R ε : ℝ) : Prop where
  pay (p : Price n) : Box R p → ∀ u, |G.charge p u - F.charge p u| ≤ ε
  perk (u : L) (i : Fin n) : bonus G (C i) u ≤ bonus F (J i) u + ε
  claim (i : Fin n) (t : F.Cell i) : K.reg t.val →
    ∃ u : G.Cell i, K.reg u.val ∧ K.d Y t.val ≤ K.d Y u.val + ε ∧
      |rk u - rk t| ≤ ε ∧ rk (t ⊓ J i) ≤ rk (u ⊓ C i) + ε

namespace Close
variable (c : Close G C F J δ)
include c

lemma rank_mark (u v : L) (i : Fin n) :
    |bonus G (C i) u - bonus F (J i) v| ≤ 2*(rdist u v + δ) := by
  rw [bonus,bonus,sub_sub_sub_comm,two_mul]
  exact (abs_sub ..).trans (add_le_add
    ((meetRank ..).trans (add_le_add le_rfl (c.mark i)))
    ((meetRank ..).trans (add_le_add le_rfl (c.cut i.castSucc))))

lemma pay (u : L) (hp : Box R p) :
    |G.charge p u - F.charge p u| ≤ (n*(R*2))*δ := by
  rw [mul_assoc,mul_assoc, FlagChain.charge, FlagChain.charge, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply le_trans (b := ∑ _i : Fin n, R * (2*δ)) _ (by simp)
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h (k) : |rk (u ⊓ G.cut k) - rk (u ⊓ F.cut k)| ≤ δ :=
    (meetRank ..).trans (by simpa using c.cut k)
  rw [← mul_sub, abs_mul, G.rk_cut_cell,F.rk_cut_cell,sub_sub_sub_comm,two_mul]
  exact mul_le_mul (box_cost hp i) ((abs_sub ..).trans (add_le_add (h _) (h _))) (abs_nonneg _)
    ((norm_nonneg _).trans hp.2)

end Close

variable {D : Degree L} (f : Fits K.reg (K.d Y) D)
include f

private lemma nearby (hg : K.regular G) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ k v, K.reg v → rdist (G.cut k) v ≤ 2*δ →
      K.d Y v ≤ K.d Y (G.cut k) + ε := by
  rw [eventually_all]
  intro k
  let := Ranked.metricSpace L
  have h : D (G.cut k) < ↑(K.d Y (G.cut k) + ε) := by
    rw [f.value (hg k), EReal.coe_lt_coe_iff]; linarith
  obtain ⟨r,pr,w⟩ := Metric.mem_nhds_iff.mp (D.upperSemicontinuous _ _ h)

  filter_upwards [eventually_lt_nhds (show 0 < r / 2 from by positivity)] with δ hd v hv hd'
  have b : v ∈ Metric.ball (G.cut k) r := by rw [Metric.mem_ball,dist_comm]; exact hd'.trans_lt (by linarith)
  have : D v < ↑(K.d Y (G.cut k) + ε) := w b
  rw [f.value hv,EReal.coe_lt_coe_iff] at this; exact this.le

private lemma cross {u v} (hu : K.reg u) (hv : K.reg v) :
    K.reg (u ⊔ v) ∧ K.reg (u ⊓ v) ∧
    K.d Y u + K.d Y v ≤ K.d Y (u ⊔ v) + K.d Y (u ⊓ v) := by
  obtain ⟨ha,hb⟩ := D.finite_sup_inf (f.finite hu) (f.finite hv)
  refine ⟨f.exact ha, f.exact hb, ?_⟩
  have h := D.supermod u v
  rwa [f.value hu, f.value hv, f.value (f.exact ha), f.value (f.exact hb),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h

private lemma clamp (hg : K.regular G)
    (bound : ∀ k v, K.reg v → rdist (G.cut k) v ≤ 2*δ →
      K.d Y v ≤ K.d Y (G.cut k) + ε/2)
    (c : Close G C F J δ)
    (t : F.Cell i) (ht : K.reg t.val) :
    ∃ u : G.Cell i, K.reg u.val ∧ K.d Y t.val ≤ K.d Y u.val + ε ∧
      rdist u.val t.val ≤ 2*δ := by
  let a := t.val ⊓ G.hi i
  have hi := rdist_sup_add_rdist_inf t.val (G.hi i) t.val (F.hi i)

  rw [sup_eq_right.mpr t.upper,inf_eq_left.mpr t.upper,rdist_self,zero_add] at hi
  have d : rdist a t.val ≤ δ :=
    (le_add_of_nonneg_left (rdist_nonneg ..)).trans (hi.trans (c.cut _))
  have lo := (rdist_sup_add_rdist_inf a (G.lo i) t.val (F.lo i)).trans
    (add_le_add d (c.cut i.castSucc))
  rw [sup_eq_left.mpr t.lower] at lo
  obtain ⟨hu,ha,h⟩ := cross f ht (hg i.succ)
  obtain ⟨hv,hb,j⟩ := cross f ha (hg i.castSucc)
  refine ⟨RankIcc.cut (G.le i) t.val, hv, ?_, ?_⟩
  · have k := bound i.succ _ hu (by
      rw [two_mul]
      exact (rdist_triangle ..).trans (add_le_add (c.cut _) (by
        rw [rdist_comm]
        exact (le_add_of_nonneg_right (rdist_nonneg ..)).trans (hi.trans (c.cut _)))))
    have w := bound i.castSucc _ hb (by
      change rdist (G.lo i) (a ⊓ G.lo i) ≤ 2*δ
      rw [rdist_comm, rdist_of_le inf_le_right, inf_comm, two_mul]
      refine (gap_triangle _ t.val a).trans (add_le_add
        ((gap_anti_right t.lower _).trans ((gap_le_rdist ..).trans (c.cut _))) ?_)
      rw [rdist_comm] at d
      exact (gap_le_rdist ..).trans d)
    change _ ≤ K.d Y (t.val ⊓ G.cut i.succ ⊔ G.cut i.castSucc) + ε
    linarith only [h,j,w,k]
  · rw [two_mul]; exact (le_add_of_nonneg_right (rdist_nonneg ..)).trans lo

omit f


lemma spots (s : K.Laws) (hg : K.regular G) (hy : M.PD Y)
    (hε : 0 < ε) (R : ℝ) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∀ {F J}, Close G C F J δ → Spot K G C F J Y R ε := by
  obtain ⟨_,f⟩ := s.fits hy
  have sm (a : ℝ) : ∀ᶠ δ in 𝓝 (0 : ℝ), a*δ < ε :=
    (show ContinuousAt (fun δ => a*δ) (0:ℝ) by fun_prop).eventually
      (eventually_lt_nhds (by simpa))
  obtain ⟨δ,pos,b,h6,hpay⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and
    (mem_nhdsWithin_of_mem_nhds ((nearby f hg (half_pos hε)).and ((sm 6).and (sm (n*(R*2))))))).exists
  change 0 < δ at pos
  refine ⟨δ,pos,by linarith,fun {F J} c => ⟨fun p hp u => (c.pay u hp).trans hpay.le, ?_, ?_⟩⟩
  · intro u i
    have := (abs_le.mp (c.rank_mark u u i)).2
    rw [rdist_self,zero_add] at this; linarith
  · intro i t ht
    obtain ⟨u,hu,h,d⟩ := clamp f hg b c t ht
    refine ⟨u,hu,h,?_,?_⟩
    · rw [u.rk_eq,t.rk_eq,sub_sub_sub_comm]
      exact (abs_sub ..).trans ((add_le_add ((abs_rk_sub_le_rdist ..).trans d)
        ((abs_rk_sub_le_rdist ..).trans (c.cut _))).trans (by linarith))

    · rw [← bonus_at, ← bonus_at]
      linarith [(abs_le.mp (c.rank_mark u.val t.val i)).1]

end Kite
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
