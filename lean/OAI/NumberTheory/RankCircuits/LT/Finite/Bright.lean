module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Restrict

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open Filter Topology

namespace Amp

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

structure Bright (A : Amp X) : Prop where
  mass : A.mass = 1
  bound : A.Bound 1 Set.univ

lemma Bright.reflect [T4Space Y] {A : Amp X} (b : A.Bright)
    {p : X → Y} (hp : Continuous p)
    {s : Set Y} (hs : IsClosed s) (w : (A.push p).Within s) :
    A.Within (p ⁻¹' s) := by
  refine within_iff_zero.mpr ?_
  intro f hf e
  by_contra ne
  obtain ⟨k,hk,u⟩ := A.exists_within
  obtain ⟨c,hc⟩ := (hk.image hf.norm).bddAbove
  obtain ⟨r,hr⟩ := exists_gt (max c 0)
  have hr' : 0 < r := (le_max_right ..).trans_lt hr
  obtain ⟨ε,hε,lo⟩ := exists_between (norm_pos_iff.mpr ne)
  let t := p '' (k ∩ {x | ε ≤ ‖f x‖})
  have ht : IsClosed t :=
    ((hk.inter_right (isClosed_le continuous_const hf.norm)).image hp).isClosed
  have dis : Disjoint t s := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,⟨-,(hx : ε ≤ ‖f x‖)⟩,rfl⟩ xs
    rw [e x xs, norm_zero] at hx
    exact hε.not_ge hx
  obtain ⟨g,gt,gs,hg⟩ := exists_continuous_zero_one_of_isClosed ht hs dis
  let a := r / ‖A f‖
  have ha : 0 < a := div_pos hr' (hε.trans lo)
  have ar : a * ‖A f‖ = r := div_mul_cancel₀ _ (hε.trans lo).ne'
  let v := a • A f
  have nv : ‖v‖ = r := by rw [norm_smul, Real.norm_of_nonneg ha.le, ar]
  let φ (y : Y) := g y • v
  have cp : Continuous φ := by unfold φ; fun_prop
  have h : A (fun x => φ (p x)) = v := by
    rw [← push_apply _ hp cp, w cp (continuous_const (y := v)) (fun y hy => by
      unfold φ
      rw [show g y = 1 from gs hy, one_smul]), eval_const, mass_push _ hp, b.mass, one_mul]
  have l : ‖A (fun x => f x + φ (p x))‖ ≤ 1 * (ε+r) := by
    refine (b.bound.restrict u).le (hf.add (cp.comp hp)) (add_nonneg hε.le hr'.le) ?_
    intro x hx
    change ‖f x + g (p x) • v‖ ≤ _
    rcases le_total ‖f x‖ ε with he|he
    · apply (norm_add_le ..).trans
      rw [norm_smul, nv, Real.norm_of_nonneg (hg _).1]
      exact add_le_add he (mul_le_of_le_one_left hr'.le (hg _).2)
    · rw [show g (p x) = 0 from gt ⟨x, ⟨hx,he⟩, rfl⟩, zero_smul, add_zero]
      exact (hc ⟨x,hx,rfl⟩).trans (((le_max_left ..).trans hr.le).trans
        (le_add_of_nonneg_left hε.le))
  rw [A.eval_add hf (by fun_prop), h, show A f + v = (1 + a) • A f by
      rw [add_smul, one_smul],
    norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, ar, one_mul] at l
  exact lo.not_ge (by simpa using l)

lemma bright_point (x : X) : (point x).Bright :=
  ⟨mass_point _, (bound_point x).mono le_rfl (Set.subset_univ _)⟩

variable [Group X] [IsTopologicalGroup X]

lemma Bright.mul {A B : Amp X} (a : A.Bright) (b : B.Bright) : (A*B).Bright :=
  ⟨by rw [mass_mul, a.mass, b.mass, one_mul],
   (a.bound.mul b.bound).mono (by simp) (Set.subset_univ _)⟩

end Amp

end OAI.NumberTheory.RankCircuits.LT
