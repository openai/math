module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Progress

/-!
# Conclusion with charge

With fixed step, no price coefficient in velocity, and strike flat
on the step width about the center. Use local second moment budgets.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {G : Game E n}

namespace Sweep

variable (S : Sweep G)

lemma window_cost (i x g) :
    S.cavg i x (g+S.s) + S.pavg i x (g-S.s) =
      (G.H i x).half g (2*S.s) / (2*S.s) := by
  rw [cavg,pavg,win_eq,win_eq,intg_translate _ _ (Book.cc _),
    intg_translate _ _ (Book.pc _),← mul_add,div_eq_inv_mul, Book.half_eq]
  rw [add_neg_cancel_right, sub_add_cancel,
    show g+S.s+S.s = g+2*S.s by ring, show g-S.s + -S.s = g-2*S.s by ring]

lemma sum_gain {g} (hg : S.Fits g) (x) :
    ∑ i, (G.pin i x (g i) S.ℓ - G.tail x S.k -
      (G.H i x).half (g i) (2*S.s) / (2*S.s)) ≤
    ∑ i, S.gain i x (g i) := by
  simp_rw [← S.window_cost,gain,sub_eq_add_neg (g _) S.s]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linarith only [S.major_p x (hg.add (-S.s))]

end Sweep

namespace Game
variable (G : Game E n) (p : Plan E n)

def allowance (i : Fin n) (x : E) (bal error : ℝ) :=
  p.a i * bal + G.D (p.u i)*G.m i + p.g i*G.y i +
    (p.T * (G.V i).tail (p.a i) 0 + G.budget i (p.a i)/p.lam) -
    G.M * (G.pin i x (p.g i) (2*p.T)-error)

private lemma upper_quote (hw : p.w = 0) (s : Sweep G) (hs : s.s = p.T)
    (hg : s.Fits p.g) (x : E) (A : ℝ)
    (ha : ∀ R : ℝ, 0 ≤ R → ∑ i, (G.H i x).half (p.g i) R ≤ A) :
    ∑ i, s.quoteAt p i x ≤
      (∑ i, G.allowance p i x (s.bal i x (p.g i)) (G.tail x s.k)) +
      p.lam*A + G.M*(A/(2*p.T)) := by
  have ga := s.sum_gain hg x
  obtain ⟨R,hR,b⟩ := s.cost_upper x hg
  have g' : (∑ i, (G.pin i x (p.g i) (2*p.T) - G.tail x s.k)) -
      A/(2*p.T) ≤ ∑ i, s.gain i x (p.g i) := by
    rw [Finset.sum_sub_distrib,← Finset.sum_div] at ga
    rw [← hs]
    exact le_trans (sub_le_sub le_rfl
      (div_le_div_of_nonneg_right (ha _ s.pos.le) s.pos.le)) ga
  have e i : s.quoteAt p i x =
      G.allowance p i x (s.bal i x (p.g i)) (G.tail x s.k) +
      p.lam * s.cost i x (p.g i) s.s +
      G.M * ((G.pin i x (p.g i) (2*p.T)-G.tail x s.k) - s.gain i x (p.g i)) := by
    rw [hs,Sweep.quoteAt,hw, show G.D.cross (p.u i) 0 = 0 by simp [Quad.cross],
      G.D.zero,allowance]; ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (b.trans (ha _ hR)) p.hlam.le))
    (mul_le_mul_of_nonneg_left (sub_le_comm.mp g') G.hM)

/-- With a horizontal energy budget near x (half convention). -/
theorem pinned [FiniteDimensional ℝ E] (ht : 0 < p.T) (hw : p.w = 0)
    (x : E) (A : ℝ)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x,
      ∀ R : ℝ, 0 ≤ R → ∑ i, (G.H i z).half (p.g i) R ≤ A+ε) :
    G.e x + (∑ i, (G.Y i).cross x (p.u i)) ≤
      (∑ i, G.allowance p i x (G.Y i x - G.m i * p.g i) 0) +
      p.lam*A + G.M*(A/(2*p.T)) := by
  let rhs := ∑ i, G.allowance p i x (G.Y i x - G.m i * p.g i) 0
  have cr : Continuous (fun ε => rhs + p.lam*(A+ε) + G.M*((A+ε)/(2*p.T))) := by fun_prop
  rw [show A = A+0 by ring]
  refine ge_of_tendsto (cr.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))) ?_
  refine mem_of_superset self_mem_nhdsWithin fun ε hε => ?_
  have hr := G.prog_r p.T
  have hs := G.prog_s p.T
  have hk := G.prog_k p.T
  obtain ⟨y,hy,eq⟩ := Mist.nearby (μ := Stage.m) (f := fun j z => ∑ i, j.s.quoteAt p i z)
    hr (tendsto_const_nhds (x := x))
    (fun j => continuous_finsetSum _ fun i _ => j.s.quote_cont p i)
  have hi (i) : Tendsto (fun j => G.allowance p i (y j) (j.s.bal i (y j) (p.g i))
      (G.tail (y j) j.s.k)) (G.progress p.T)
      (𝓝 (G.allowance p i x (G.Y i x - G.m i * p.g i) 0)) := by
    have cp : Continuous (fun z => G.pin i z (p.g i) (2*p.T)) :=
      (G.pin_cont i (by positivity)).comp (continuous_id.prodMk continuous_const)
    unfold allowance
    exact (((((bal_limit hs hy i (p.g i)).const_mul _).add_const _).add_const _).add_const _).sub
      (((cp.continuousAt.tendsto.comp hy).sub (G.tendsto_tail hy hk)).const_mul _)
  have di (i) := partial_bal (tendsto_id (x := G.progress p.T))
    (tendsto_const_nhds (x := x)) i (p.g i) (p.u i)
  refine le_of_tendsto_of_tendsto ((Mist.tendsto_blur hr (tendsto_const_nhds (x := x))
      (f := G.e) (by fun_prop)).add (tendsto_finsetSum _ (fun i _ => di i)))
    (((tendsto_finsetSum _ (fun i _ => hi i)).add_const (p.lam*(A+ε))).add_const
      (G.M*((A+ε)/(2*p.T)))) ?_
  filter_upwards [eventually_all.mpr (fun i => hk.eventually (eventually_ge_atTop |p.g i|)),
    hs.eventually (G.later_s ht),hy.eventually (ha ε hε)] with j hj htj hjy
  refine le_trans ?_ (G.upper_quote p hw j.s htj (j.s.fits hj) (y j) _ hjy)
  rw [← eq j]
  have h := j.s.moment p j.m x (fun i => Or.inr ⟨htj.symm,hj i⟩)
  simp only [hw,Mist.partial_zero,sub_zero] at h
  rw [Finset.sum_sub_distrib, ← Abacus.sum] at h
  exact le_sub_iff_add_le.mp h
