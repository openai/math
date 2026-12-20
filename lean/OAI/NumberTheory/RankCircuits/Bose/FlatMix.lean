module

public import OAI.NumberTheory.RankCircuits.Bose.Flat

/-! # Convexity on asymptotic flats -/

@[expose] public section
noncomputable section

open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

namespace OAI.NumberTheory.RankCircuits.Bose

open Chip

variable {ι : Type*} {E S K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field K]

namespace Heat
variable (L : Heat ι E K S) [Price.Geometry]

omit [Price.Geometry] in
private lemma err_tendsto {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (x y z : E) (h : z = (1-t) • x + t • y) :
    Tendsto (fun i =>
      (1-t)*(L.price i).d (L.site i x) (L.site i z)^2 +
      t*(L.price i).d (L.site i y) (L.site i z)^2 -
      t*(1-t)*(L.price i).d (L.site i x) (L.site i y)^2) L.u (𝓝 0) := by
  convert (((L.metric x z).pow 2).const_mul (1-t)).add
      (((L.metric y z).pow 2).const_mul t)
    |>.sub (((L.metric x y).pow 2).const_mul (t*(1-t))) using 2
  rw [dist_eq_norm,dist_eq_norm y,dist_eq_norm x y]
  rw [show x-z = t • (x-y) by rw [h]; module,
    show y-z = -((1-t) • (x-y)) by rw [h]; module,
    norm_smul,norm_neg,norm_smul, Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  ring

variable {I : Type} [Fintype I]

private lemma mix_strict {r : Pair E} (p q m : I → Pair E)
    (hp : Good r (Finset.univ.image p))
    (hq : Good r (Finset.univ.image q))
    (hm : Good r (Finset.univ.image m))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hmv : ∀ j, (m j).site = (1-t) • (p j).site + t • (q j).site)
    (he : ∀ j, (m j).score < (1-t)*(p j).score+t*(q j).score) :
    L.U r (Finset.univ.image m) ≤
      (1-t)*L.U r (Finset.univ.image p) + t*L.U r (Finset.univ.image q) := by
  choose! d hd hi using fun i (h : 0 < L.t i) =>
    model_approx (L.price i) (L.pair i r) (L.pair i ∘ p) (L.pair i ∘ q)
      (L.pair i ∘ m) ht (fun j => by
        simp only [pair,billPair,Function.comp_apply,← mul_div_assoc,← add_div]
        exact div_lt_div_of_pos_right (he j) h)
  have hd0 (j) : Tendsto (fun i => d i j) L.u (𝓝 0) := by
    have h := L.err_tendsto ht _ _ _ (hmv j)
    have h' := h.sqrt
    rw [Real.sqrt_zero] at h'
    refine squeeze_zero' (L.tpos.mono fun i hi => (hd i hi j).1) ?_ h'
    exact L.tpos.mono fun i hi => Real.le_sqrt_of_sq_le (hd i hi j).2

  have hh (j) : Tendsto (fun i => hingeCost (d i j) ((1-t)*(L.pair i (p j)).score +
      t*(L.pair i (q j)).score-(L.pair i (m j)).score)) L.u (𝓝 0) := by
    convert hinge_tendsto (hd0 j)
      ((((L.tendsto_score (p j)).const_mul (1-t)).add
        ((L.tendsto_score (q j)).const_mul t)).sub (L.tendsto_score (m j)))
      (L.tpos.mono fun i hi => (hd i hi j).1) ?_ using 2
    · simp [hingeCost]
    · rw [← mul_div_assoc, ← mul_div_assoc,← add_div,← sub_div]
      exact div_pos (sub_pos.mpr (he j)) L.pos
  have htend := tendsto_finsetSum Finset.univ fun j _ => hh j
  rw [Finset.sum_const_zero] at htend
  conv_rhs => rw [← add_zero ((1-t)*_+t*_)]
  refine le_of_tendsto_of_tendsto (L.tendsto_thermal hm)
    ((((L.tendsto_thermal hp).const_mul _).add
      ((L.tendsto_thermal hq).const_mul _)).add htend) ?_
  filter_upwards [L.tpos] with i h
  rw [← EReal.coe_le_coe_iff,EReal.coe_add,EReal.coe_add,EReal.coe_mul,EReal.coe_mul,
    coe_thermal _ hp _ h,coe_thermal _ hq _ h,coe_thermal _ hm _ h,
    Finset.image_image,Finset.image_image,Finset.image_image]
  exact hi i h

private lemma mix_eq {r : Pair E} (p q m : I → Pair E)
    (hp : Good r (Finset.univ.image p))
    (hq : Good r (Finset.univ.image q))
    (hm : ∀ j, (m j).score < r.score)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hmv : ∀ j, (m j).site = (1-t) • (p j).site + t • (q j).site)
    (he : ∀ j, (m j).score ≤ (1-t)*(p j).score+t*(q j).score) :
    L.U r (Finset.univ.image m) ≤
      (1-t)*L.U r (Finset.univ.image p) + t*L.U r (Finset.univ.image q) := by
  let gap (j) := (r.score - (m j).score)/2
  have hgap (j) : 0 < gap j := by unfold gap; linarith [hm j]
  let u (e : ℝ) (j) := adjust (e*gap j) (m j)
  have hu (e) (h : e ≤ 1) : Good r (Finset.univ.image (u e)) := by
    rintro x hx
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hx
    left
    change (m j).score + e * gap j < _
    have := mul_le_mul_of_nonneg_right h (hgap j).le
    unfold gap at *
    linarith [hm j]
  let target := (1-t)*L.U r (Finset.univ.image p) + t*L.U r (Finset.univ.image q)

  have htend : Tendsto (fun e : ℝ => (1-e)*target+e*L.U r (Finset.univ.image (u 1)))
      (𝓝[>] 0) (𝓝 target) := by
    have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((he.const_sub 1).mul_const target).add
      (he.mul_const (L.U r (Finset.univ.image (u 1))))
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with e (he0 : 0 < e) (he1 : e < 1)
  have hlow : L.U r (Finset.univ.image (u (-e))) ≤ target :=
    L.mix_strict p q _ hp hq (hu _ (by linarith)) ht hmv
      (fun j => lt_of_lt_of_le
        (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (neg_neg_of_pos he0) (hgap j))) (he j))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hlow (by linarith)) le_rfl)
  refine L.mix_strict _ _ _ (hu _ (by linarith)) (hu 1 le_rfl) ?_
    ⟨he0.le,he1.le⟩ ?_ ?_
  · rintro x hx
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hx
    exact .inl (hm j)
  · simp [u,adjust,← add_smul]
  · intro j
    simp only [u,adjust]
    linarith [mul_pos (mul_pos he0 he0) (hgap j)]

lemma U_mix {r : Pair E} (F G H : Finset (Pair E))
    (hf : Good r F) (hg : Good r G) (hh : Good r H)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hm : ∀ m ∈ H, ∃ p ∈ insert r F, ∃ q ∈ insert r G,
      m.site = (1-t) • p.site + t • q.site ∧ m.score ≤ (1-t)*p.score + t*q.score) :
    L.U r H ≤ (1-t)*L.U r F + t*L.U r G := by
  let m := fun i : ↥(H.erase r) => i.val
  have hmem (i) : m i ∈ H := Finset.mem_of_mem_erase i.property
  choose p hp q hq hsite hscore using fun i => hm _ (hmem i)
  have hp' : Finset.univ.image p ⊆ insert r F := by
    intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
    exact hp i
  have hq' : Finset.univ.image q ⊆ insert r G := by
    intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
    exact hq i
  have hum := L.mix_eq p q m (hf.insert.subset hp') (hg.insert.subset hq')
    (fun i => (hh _ (hmem i)).resolve_right (Finset.mem_erase.mp i.property).1)
    ht hsite hscore
  rw [← L.U_insert r F, ← L.U_insert r G]
  have e : insert r (Finset.univ.image m) = insert r H := by
    ext x
    by_cases h : x=r <;> simp [m,h]
  rw [← L.U_insert r (Finset.univ.image m), e, L.U_insert] at hum
  exact hum.trans (add_le_add
    (mul_le_mul_of_nonneg_left (L.U_mono hf.insert hp') (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (L.U_mono hg.insert hq') ht.1))

end Heat
