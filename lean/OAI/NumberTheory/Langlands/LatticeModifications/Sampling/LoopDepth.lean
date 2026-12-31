module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Loop

/-! # Choosing a loop with integral slopes -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Filter Topology Wall

variable {ι : Type} {a b : ℝ} {x y t : ι → ℝ}

private lemma int_step {x y : ℝ} (h : x < y) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ n : ℤ, x < n * s ∧ (n : ℝ) * s < y := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with s hs
  exact ⟨⌊x / s⌋ + 1,by
    push_cast
    exact (div_lt_iff₀ hs.1).mp (Int.lt_floor_add_one _),by
    push_cast
    linarith [(le_div_iff₀ hs.1).mp (Int.floor_le (x / s)),hs.2]⟩

private lemma step [Finite ι] (ha : 0 < a) (hb : 0 < b)
    (gap : ∀ i, a * x i + b * y i < (a+b) * t i) :
    ∃ l r : ℝ, l < 0 ∧ 0 < r ∧ a*l+b*r=0 ∧ ∃ n : ι → ℤ,
      (∀ᶠ z in 𝓝 l, ∀ i, x i < t i + n i * z) ∧
      (∀ᶠ z in 𝓝 r, ∀ i, y i < t i + n i * z) := by
  have g i : (y i - t i)/a < (t i - x i)/b :=
    (div_lt_div_iff₀ ha hb).mpr (by linarith [gap i])
  obtain ⟨s,e,ps⟩ := ((eventually_all.mpr fun i => int_step (g i)).and self_mem_nhdsWithin).exists
  choose n lower upper using e
  refine ⟨_,_,neg_lt_zero.mpr (mul_pos hb ps),mul_pos ha ps,by ring,n,?_,?_⟩
  all_goals
    refine eventually_all.mpr fun i =>
      (continuous_const.add (continuous_const.mul continuous_id')).continuousAt.eventually
        (lt_mem_nhds ?_)
    simp only [Pi.add_apply,Pi.mul_apply]
  · linarith [(lt_div_iff₀ hb).mp (upper i)]
  · linarith [(div_lt_iff₀ ha).mp (lower i)]

lemma loopBand [Finite ι] {G : Ground} (F : FieldOver G) (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (gap : ∀ i, a * x i + b * y i < (a+b) * t i) :
    ∃ l r m p q : ℝ, l < 0 ∧ 0 < r ∧ r < m ∧ a*l+b*r=0 ∧
      Nonempty (Loop F l m p q) ∧ ∃ n : ι → ℤ,
        (∀ᶠ z in 𝓝 l, ∀ i, x i < t i + n i * z) ∧
        (∀ᶠ z in 𝓝 r, ∀ i, y i < t i + n i * z) ∧
        ∀ i, ∃ h > 0, ∀ z ∈ Set.Icc p q, h ≤ t i + n i * z := by
  obtain ⟨l,r,lo,hi,e,n,c,d⟩ := step ha hb gap
  obtain ⟨p,hp,pl⟩ := ((c.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Iio l))).exists
  obtain ⟨q,hq,rq⟩ := ((d.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi r))).exists
  obtain ⟨m,s,w⟩ := exists_between (show r < q from rq)
  refine ⟨l,r,m,p,q,lo,hi,s,e,Loop.obtain F pl lo (hi.trans s) w,n,c,d,fun i => ?_⟩
  rcases le_total 0 (n i : ℝ) with h|h
  · exact ⟨_,(hx i).trans_lt (hp i),
      fun _ hz => add_le_add_right (mul_le_mul_of_nonneg_left hz.1 h) _⟩
  · exact ⟨_,(hy i).trans_lt (hq i),
      fun _ hz => add_le_add_right (mul_le_mul_of_nonpos_left hz.2 h) _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
