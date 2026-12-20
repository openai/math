module
public import OAI.NumberTheory.ShaFiniteness.Jets.Focus
public import OAI.NumberTheory.ShaFiniteness.Jets.Coarsen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Classical

variable {E : Geo} {u : Param} {m d j k : ℕ} {ε R τ : ℝ}

/-- Intermediate cost before relaxing from linear to quadratic in `u.L`. -/
@[money_unfold] def sharp (u : Param) (n : ℝ) := Real.exp (1e21 * n * u.L)

@[money_unfold] def mMax (u : Param) := Real.exp (1e18 * u.L)

namespace LocParams

attribute [local money_unfold] Focus.inner Focus.outer Focus.cost Focus.r

lemma numerics (h : LocParams u d j k ε τ R) (hR : R ≤ 1)
    (hd : d ≤ u.D) (hj : 0 < j) (hm : (m:ℝ) ≤ mMax u)
    (F : Focus E) (hs : F.s ^ 1000 ≤ u.L) (hb : F.b = buffer ε R) :
    ∃ n : ℕ,
      (n * 2 * k : ℝ) ≤ ε * F.r^2 / 8 * (j * (d:ℝ)^2 * k) ∧
      F.error m j k n (j * (d:ℝ)^2 * k) (sharp u (j+k)) ≤ Real.exp (-τ) := by
  obtain ⟨he,he',ht,hR',mesh⟩ := h
  let n := ⌈1e30 * (τ + (j + (k : ℝ)) * u.L)⌉₊
  refine ⟨n, ?_, ?_⟩
  · money only [mesh,ht,hj,hb,F.two,hs,he,hR']
  · rw [Focus.error]
    generalize hN : (j * (d : ℝ)^2 * k) = N
    let C := sharp u (j+k)
    rw [show N * ((N * ((F.inner ^ n * F.cost m ^ j * F.cost m ^ k) * C)) *
        (F.outer ^ n * F.cost m ^ j * 1)) =
      N^2 * (F.inner * F.outer)^n * (F.cost m)^(j+k+j) * C by ring]
    have hc : 0 ≤ F.cost m ∧ F.cost m ≤ Real.exp (1e20*u.L) := by money [F.two,hR]
    have ho : 0 ≤ F.inner*F.outer ∧ F.inner*F.outer ≤ Real.exp (-1) := by
      money only [F.two,F.pos]
    generalize F.cost m = c at *
    generalize F.inner * F.outer = i at *
    have hn : N^2 ≤ C := by
      money (budget := 600000) only [hN,hd,hj]
    have hcp : c^(j+k+j) ≤ C := by
      apply (pow_le_pow_left₀ hc.1 hc.2 _).trans
      rw [← Real.exp_nat_mul]
      money only
    have hi : i^n ≤ Real.exp (-n) := by simpa [Real.exp_neg] using
      (pow_le_pow_left₀ ho.1 ho.2 n |>.trans_eq (Real.exp_nat_mul _ n).symm)
    have hcp0 := pow_nonneg hc.1 (j+k+j)
    have hi0 := pow_nonneg ho.1 n
    generalize c^(j+k+j) = cp at *
    generalize i^n = ip at *
    money only [hn,hcp,hcp0,hi,hi0,ht]

end LocParams

namespace Packet

lemma clustered [NeZero d] [NeZero m] {H : Packet E d j} {P}
    (h : H.Clear P) (hp : LocParams u d j k ε τ R)
    (hd : d ≤ u.D) (hm : (m:ℝ) ≤ mMax u)
    (e : AutC) (hs : E.slack (.inf e) ^ 1000 ≤ u.L)
    (hc : ∀ i l, ‖e (H.test P m k i l)‖ ≤ sharp u (j+k))
    {src dst : Leaf d j k → Grid u.D}
    (hsrc : ∀ l, (src l).val = E.auto e l.1.1.val)
    (hdst : ∀ i, (dst i).val = E.auto e (P + i.1.1.val)) :
    Clustered src dst ((H.test P m k).map e) ε R τ := by
  rcases le_total 1 R with hR|hR
  · exact clustered_large _ _ _ hp.eps_pos.le hR
  let F : Focus E := ⟨e, buffer ε R, by money only [hp.eps_pos,hp.radius_pos],
    by money only [hp.eps_pos,hp.radius_pos,hp.eps_lt,hR]⟩
  obtain ⟨n,hn,herr⟩ := hp.numerics hR hd H.j_pos hm F hs rfl
  have hr : 2 * F.r ≤ F.b := by unfold Focus.r; mist only [F.two,F.pos]
  apply clustered_of_local _ _ _ hp.eps_pos hp.eps_lt hp.radius_pos hR F.r_pos hr
  intro Q
  obtain ⟨Q,rfl⟩ := (E.auto e).surjective Q
  obtain ⟨M,hM,hM'⟩ := F.approximate m h Q n hc
  refine ⟨M.map e, ?_, ?_⟩
  · rw [card_leaf, show (M.map e).rank = M.rank from rank_map e.toRingHom M]
    apply (Nat.cast_le.mpr hM).trans
    push_cast
    exact hn
  · intro i l hi hl
    rw [hdst, dist_eq_norm, ← map_sub] at hi
    rw [hsrc, dist_eq_norm, ← map_sub] at hl
    rw [Matrix.map_apply, Matrix.map_apply, ← map_sub]
    apply (hM' i l hi hl).trans
    rw [card_leaf]
    push_cast
    exact herr

lemma localizes [NeZero d] [NeZero m] {H : Packet E d j} {P} {K : Amb}
    (h : H.Clear P) (hp : LocParams u d j k ε τ R)
    (hd : d ∣ u.D) (hP : P ∈ grid u.D) (hm : (m:ℝ) ≤ mMax u)
    (hs : ∀ e, E.slack (.inf e) ^ 1000 ≤ u.L)
    (hc : ∀ (e : AutC) i l, ‖e (H.test P m k i l)‖ ≤ sharp u (j+k))
    {ι : Type} [Fintype ι] (a : ι ≃ Leaf d j k) (A : Matrix ι ι K)
    (ha : ∀ i l, (A i l : ℂ) = H.test P m k (a i) (a l)) :
    Localizes E u (fun i => (a i).1.1) P ε τ R A := by
  intro e
  have he Q (hq : Q ∈ grid u.D) : E.auto e Q ∈ grid u.D := by
    rw [mem_grid, ← map_nsmul, mem_grid.mp hq,map_zero]
  let s (t : Grid d) : Grid u.D := ⟨_, he _ (grid_mono hd t.property)⟩
  let z (t : Grid d) : Grid u.D := ⟨_, he _ (add_mem hP (grid_mono hd t.property))⟩
  obtain ⟨l,hl,F,hF,hF'⟩ := clustered h hp (Nat.le_of_dvd u.D_pos hd) hm e (hs e)
    (hc e) (src := fun i => s i.1.1) (dst := fun i => z i.1.1)
    (fun _ => rfl) (fun _ => rfl)
  refine ⟨l ∘ s, l ∘ z, ?_, fun t => hl (s t), ?_, F.submatrix a a, ?_, ?_⟩
  · intro hp0
    have : s = z := by ext t; simp [s,z,hp0]
    rw [this]
  · intro t
    rw [add_comm]
    exact hl (z t)
  · rwa [Matrix.rank_submatrix, Fintype.card_congr a]
  · intro i j
    rw [ha]
    exact hF' (a i) (a j)

end Packet
end OAI.NumberTheory.ShaFiniteness.Jets
