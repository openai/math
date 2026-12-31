module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Pair

/-!
# Perturbed overlap contest
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter Topology

/-- Maximize after adding a small convex perturbation, assuming existence
for all linear perturbations. -/
lemma quadratic_max {X : Type} (P : X → Prop) (f r : X → ℝ)
    (b : ∀ x, r x ∈ Set.Icc 0 1)
    (lin : ∀ t : ℝ, ∃ x, P x ∧ ∀ y, f y + t*r y ≤ f x + t*r x)
    {δ : ℝ} (hp : 0 ≤ δ) :
    ∃ x, P x ∧ ∀ y, f y + δ*(r y)^2 ≤ f x + δ*(r x)^2 := by
  choose x p h using lin
  let g (t) := f (x t) + t*r (x t)
  have bound (s t) : g s - g t ≤ |s-t| := by
    calc
      _ ≤ g s - (f (x s) + t*r (x s)) := sub_le_sub_left (h t _) _
      _ = (s-t)*r (x s) := by unfold g; ring
      _ ≤ |s-t| * 1 := mul_le_mul (le_abs_self _) (b _).2 (b _).1 (abs_nonneg _)
      _ = _ := mul_one _
  have cg : Continuous g := by
    apply LipschitzWith.continuous (K:=1)
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_sub_le_iff]
    exact ⟨bound s t, by rw [abs_sub_comm]; exact bound t s⟩
  have : Continuous (fun t => g (2*δ*t) - δ*t^2) := by fun_prop
  obtain ⟨t,_,m⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) this.continuousOn
  refine ⟨_,p (2*δ*t),fun y => ?_⟩
  have k : f y + _ ≤ g _ := h (2*δ*r y) y
  have m' : g _ - _ ≤ g (2*δ*t) - _ := m (b y)
  unfold g at k m'
  linarith [mul_nonneg hp (sq_nonneg (t-r (x (2*δ*t))))]

variable {t : Terrain} {d : Desk t}
  {I : Type} [Fintype I]

/-- Pay for meets with low x; high y pays rent, penalty for missing z
(total join), and receives small convex bonus ensuring stability. -/
def winnings (p : d.Pair) (x : I → d.F.Single) (z : d.F.Single) (δ : ℝ) (y) :=
    ((∑ i, rk (p.low (x i) ⊓ p.high y)) - (1-δ)*rk y
      - δ⁻¹*gap (p.high y) (p.low z)) + δ*(rk y)^2

variable {p : d.Pair} (x : I → d.F.Single) (z : d.F.Single) {δ : ℝ}

lemma won (h : p.Optimal) (hp : 0 < δ) :
    ∃ v, d.Horiz v ∧ ∀ y, winnings p x z δ y ≤ winnings p x z δ v := by
  let f y := ((∑ i, rk (p.low (x i) ⊓ p.high y)) - (1-δ)*rk y
      - δ⁻¹*gap (p.high y) (p.low z))
  refine quadratic_max _ f _ (fun y => ⟨rk_nonneg _, (rk_mono le_top).trans_eq d.F.len_one⟩)
    (fun s => ?_) hp.le
  let a (i : Option I) := i.elim z x
  let w (i : Option I) := i.elim δ⁻¹ (fun _ => (1:ℝ))
  let t := (1-δ)+δ⁻¹-s
  obtain ⟨v,hv⟩ := h _ a w
    (by rintro (_|_); exact inv_nonneg_of_nonneg hp.le; exact zero_le_one) t
  have e y : f y + s*rk y = p.score a w t y := by
    simp only [Desk.Pair.score,a,w,Fintype.sum_option,Option.elim_none,Option.elim_some,
      one_mul,t,f,gap,p.high.rk_app]
    rw [inf_comm (p.high y)]
    ring
  exact ⟨_,⟨v,rfl⟩,fun y => by rw [e,e]; exact hv y⟩

lemma stable (hp : 0 < δ) {v} (max : ∀ y, winnings p x z δ y ≤ winnings p x z δ v)
    {y} (e : rk y = rk v) :
    δ * (rdist y v)^2 ≤ 2*(winnings p x z δ v - winnings p x z δ y) := by
  let a w := ∑ i, rk (p.low (x i) ⊓ p.high w)
  have m : a y + a v ≤ a (y ⊔ v) + a (y ⊓ v) := by
    unfold a
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have k := gap_sup_add_gap_inf (p.low (x i)) (p.low (x i)) (p.high y) (p.high v)
    rw [sup_idem, inf_idem, ← p.high.app_sup, ← p.high.app_inf] at k
    unfold gap at k
    linarith
  have k := mul_le_mul_of_nonneg_left
    (gap_sup_add_gap_inf (p.high y) (p.high v) (p.low z) (p.low z))
    (inv_nonneg_of_nonneg hp.le)
  rw [sup_idem,inf_idem, ← p.high.app_sup, ← p.high.app_inf] at k
  have s : rk (y ⊔ v) = 2*rk v - rk (y ⊓ v) := by linarith [rk_sup_add_rk_inf y v]
  have u := max (y ⊔ v)
  have l := max (y ⊓ v)
  rw [rdist,gap,gap,inf_comm v]
  unfold a at m
  unfold winnings at *
  rw [s] at u
  rw [e]
  linarith only [k,m,u,l]

variable (p)

lemma w_flat {y} (h : d.Horiz y) :
    winnings p x z δ y =
      ((∑ i, rk (x i ⊓ y)) - (1-δ)*rk y - δ⁻¹*gap y z) + δ*(rk y)^2 := by
  obtain ⟨_,rfl⟩ := h
  simp only [winnings, ← p.horizontal, ← p.low.app_inf, p.low.rk_app,p.low.gap_app]

lemma w_lower (hp : 0 < δ) (hd : δ ≤ 1)
    {y} (h : d.Horiz y) (i) (le : x i ≤ z) (g : gap y (x i) ≤ δ^2/4*rk y) :
    δ*rk y/2 ≤ winnings p x z δ y := by
  rw [w_flat _ _ _ h]
  have i1 : rk y - δ/4*rk y ≤ rk (x i ⊓ y) := by
    rw [inf_comm]
    rw [gap] at g
    linarith [mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith) (rk_nonneg y)]
  have m := i1.trans (Finset.single_le_sum (f:=fun j => rk (x j ⊓ y))
    (fun _ _ => rk_nonneg _) (Finset.mem_univ i))
  have g' : δ⁻¹ * gap y z ≤ δ/4*rk y := by
    rw [inv_mul_le_iff₀ hp]
    have : gap y z ≤ gap y (x i) :=
      sub_le_sub_left (rk_mono (inf_le_inf_left _ le)) _
    linarith
  linarith [mul_nonneg hp.le (sq_nonneg (rk y))]

lemma w_upper (hp : 0 < δ) (hd : δ ≤ 1)
    {y} (h : d.Horiz y) (n : 0 ≤ winnings p x z δ y) :
    winnings p x z δ y ≤ (Nat.card I + 1)*rk y ∧
    gap y z ≤ δ*((Nat.card I + 1)*rk y) ∧
    (1-2*δ)*rk y ≤ ∑ i, rk (x i ⊓ y) := by
  have m : ∑ i, rk (x i ⊓ y) ≤ Nat.card I * rk y := by
    have : ∑ i, rk (x i ⊓ y) ≤ ∑ _i : I, rk y :=
      Finset.sum_le_sum fun _ _ => rk_mono inf_le_right
    simpa [Nat.card_eq_fintype_card] using this
  have one : rk y ≤ 1 := (rk_mono le_top).trans_eq d.F.len_one
  have b := mul_le_mul_of_nonneg_left (show (rk y)^2 ≤ rk y by nlinarith [rk_nonneg y]) hp.le
  have g := mul_nonneg (inv_nonneg_of_nonneg hp.le) (gap_nonneg y z)
  have d := mul_le_mul_of_nonneg_right hd (rk_nonneg y)
  rw [w_flat _ _ _ h] at n ⊢
  exact ⟨by linarith, (inv_mul_le_iff₀ hp).mp (by linarith), by linarith⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
