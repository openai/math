module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Meter.Micrometer
public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor

/-! Multiplication of instrument readouts forces inclusion of slope levels. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

namespace Meter

open Random Filter
open scoped NNReal

variable {L M N : Type}
variable [CompleteLattice L] [Ranked L] [CutOK L]
variable [CompleteLattice M] [Ranked M] [CutOK M]
variable [CompleteLattice N] [Ranked N] [CutOK N]


variable {T H : Type} [AddCommGroup T]

/-- Inclusion of products of constrained evaluations. -/
def Fires (i : Instrument T L H) (j : Instrument T M H) (k : Instrument T N H)
    (P : IndepPair L M N) : Prop :=
  ∀ X Y Z, (∀ x, P.rect (X x) (Y x) ≤ Z x) →
    ∀ u v, ∃ w, k.wt w = i.wt u + j.wt v ∧
      ∀ x, P.rect (i.read u X x) (j.read v Y x) ≤ k.read w Z x

variable {P : IndepPair L M N} {ι : Type} [Fintype ι]
variable {I : ℕ → Instrument T L H} {J : ℕ → Instrument T M H}
variable {K : ℕ → Instrument T N H} {D : Degree L} {E : Degree M} {C : Degree N}

omit [CutOK N] in
lemma gap_bound {a a' : L} {b b' : M} {c c' : N} {ε : ℝ}
    (ha : gap a a' ≤ ε) (hb : gap b b' ≤ ε) (hc : gap c' c ≤ ε)
    (h : P.rect a' b' ≤ c') :
    gap (P.rect a b) c ≤ (rk (⊤ : L) + rk (⊤ : M) + 1) * ε := by
  have h₁ := mul_le_mul ha (rk_mono (a:=b) le_top) (rk_nonneg b) ((gap_nonneg ..).trans ha)
  have h₂ := mul_le_mul hb (rk_mono (a:=a⊓a') le_top) (rk_nonneg _) ((gap_nonneg ..).trans hb)
  refine (gap_triangle _ (P.rect a' b') _).trans ?_
  have h₃ := (gap_mono_left h c).trans hc
  rw [gap, P.rect_inf_rect, P.rk_rect, P.rk_rect]
  rw [gap] at h₁ h₂
  linarith only [h₁,h₂,h₃]

lemma width_choice (a b t δ : ℝ) (ht : t + 3*δ < a+b) :
    ∀ᶠ n : ℕ in atTop, ∃ x y : ℤ, (n:ℝ)^2 * (-a+δ) ≤ x ∧
      (n:ℝ)^2 * (-b+δ) ≤ y ∧ ↑(x+y : ℤ) ≤ (n:ℝ)^2 * (-t-δ) := by
  filter_upwards [((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    |>.eventually (eventually_ge_atTop (2 / (a+b-(t+3*δ)))))] with n hn
  rw [div_le_iff₀ (sub_pos.mpr ht), Function.comp_apply] at hn
  exact ⟨_,_,Int.le_ceil _, Int.le_ceil _, by
    push_cast; linarith only [hn, Int.ceil_lt_add_one ((n:ℝ)^2*(-a+δ)),
      Int.ceil_lt_add_one ((n:ℝ)^2*(-b+δ))]⟩

variable [Infinite T] [Random.API]

lemma tensor_le (hi : Probes I D) (hj : Probes J E) (hk : Probes K C)
    (hf : ∀ᶠ n in atTop, Fires (I n) (J n) (K n) P)
    (htor : IsAddTorsion T) (θ : ι → ℝ≥0)
    (A : ι → L) (B : ι → M) :
    P.tensor (D + tax θ A).hn (E + tax θ B).hn ≤
      (C + tax θ (fun i => P.rect (A i) (B i))).hn := by
  let F i := P.rect (A i) (B i)
  rw [P.tensor_le_iff]
  intro a b
  rw [Score.ge_eq _ (a+b)]
  refine le_iInf₂ fun t ht => gap_eq_zero.mp (le_antisymm ?_ (gap_nonneg ..))
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 0 < (a+b-t)/3 by linarith)
  let m := rk (⊤ : L) + rk (⊤ : M) + 1
  have hm : 0 < m := by linarith only [rk_nonneg (⊤ : L), rk_nonneg (⊤ : M)]
  refine le_of_forall_pos_le_add fun z hz => ?_
  let ε := z/m
  have hε : 0 < ε := div_pos hz hm
  rw [zero_add, ← show m * ε = z from mul_div_cancel₀ _ hm.ne']
  obtain ⟨U,h⟩ := Random.API.sampling T htor θ
  have hn : Tendsto Draw.n U atTop := h.map.le
  have hU : U.NeBot := by rw [← map_neBot_iff (f:=Draw.n), h.map]; infer_instance
  obtain ⟨d,hA,hB,hC,hf,hi,hj,x,y,hx,hy,hxy⟩ :=
    ((reads θ h hi A a hδ hε).and ((reads θ h hj B b hδ hε).and
      ((reads θ h hk F t hδ hε).and (hn.eventually (hf.and (hi.eventually_good.and
        (hj.eventually_good.and (width_choice a b t δ (by linarith))))))))).exists
  obtain ⟨q,hq⟩ := (Set.finite_range d.pos).exists_notMem
  have hq' : d.Free q := fun j he => hq ⟨j,he⟩
  obtain ⟨w,hw,hr⟩ := hf (d.pin A) (d.pin B) (d.pin F) (by
    intro r
    refine le_iInf₂ fun j hj => ?_
    subst r
    exact P.rect_mono (d.pin_pos_le A j) (d.pin_pos_le B j)) ((I d.n).center x) ((J d.n).center y)
  exact gap_bound ((hA _ q).2 (by rw [hi.wt_center]; exact hx) hq')
    ((hB _ q).2 (by rw [hj.wt_center]; exact hy) hq')
    ((hC w q).1 (by rw [hw, hi.wt_center, hj.wt_center]; exact hxy))
    (hr q)



end Meter

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
