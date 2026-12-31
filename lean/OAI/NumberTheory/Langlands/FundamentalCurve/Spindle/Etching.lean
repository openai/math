module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cloud

/-!
# Robustness of moments under final rounding
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open Filter Topology

variable {I : Type}

/-- A finite etching through a toll alphabet. -/
structure Etching (L : Filter I) (c : I → Card) (a : ℝ) {Λ : Type}
    (τ : BaseToll Λ) (tag : ∀ i, (c i).Ω → Λ) : Prop extends Target L c a where
  fourth : ∃ B, ∀ i j, (c i).gpow j 4 ≤ B
  symm (z) : (τ z).IsSymm
  close : ∀ ε > 0, ∀ᶠ i in L, ∀ k, ‖dots (τ (tag i k)) - (c i).t k‖ < ε

namespace Etching

variable {L : Filter I} {c : I → Card} {a : ℝ}
variable {Λ : Type} {τ : BaseToll Λ} {tag : ∀ i, (c i).Ω → Λ}

lemma re {J : Type} {F : Filter J} (h : Etching L c a τ tag)
    {f : J → I} (hf : Tendsto f F L) :
    Etching F (c ∘ f) a τ (fun j => tag (f j)) where
  v x := (h.v x).comp hf
  w x := (h.w x).comp hf
  e x y := (h.e x y).comp hf
  dt := h.dt.comp hf
  cross x y := (h.cross x y).comp hf
  fourth := h.fourth.imp fun _ g j => g (f j)
  symm := h.symm
  close ε hε := hf.eventually (h.close ε hε)

variable [Finite Λ] (h : Etching L c a τ tag)

private lemma uniform (f : Triple → ℝ) (hf : Continuous f)
    (ε : ℝ) (hε : 0 < ε) (h : Etching L c a τ tag) :
    ∀ᶠ i in L, ∀ k, |f (dots (τ (tag i k))) - f ((c i).t k)| < ε := by
  have hm (z) : ∀ᶠ i in L, ∀ k, tag i k = z →
      |f (dots (τ z)) - f ((c i).t k)| < ε := by
    obtain ⟨δ,hδ,hs⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := dots (τ z))) ε hε
    filter_upwards [h.close δ hδ] with i hi k hk
    rw [← Real.dist_eq, dist_comm]
    apply hs
    rw [dist_comm, dist_eq_norm, ← hk]; exact hi k
  filter_upwards [eventually_all.mpr hm] with i hi k
  exact hi _ _ rfl

include h

private lemma transfer (hc : ∀ i, (c i).Legal) (f : Triple → ℝ) (hf : Continuous f)
    (wt : ∀ i, (c i).Ω → ℝ) (H : ∃ B, ∀ i, (c i).avg (fun k => |wt i k|) ≤ B)
    {r : ℝ}
    (ht : Tendsto (fun i => (c i).avg (fun k => wt i k * f ((c i).t k))) L (𝓝 r)) :
    Tendsto (fun i => (c i).avg (fun k => wt i k * f (dots (τ (tag i k))))) L (𝓝 r) := by
  obtain ⟨B,H⟩ := H
  refine ht.congr_dist ?_
  apply tendsto_order.2
  refine ⟨fun y hy => Eventually.of_forall fun _ => hy.trans_le dist_nonneg, fun ε hε => ?_⟩
  let δ := ε / (|B|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [uniform f hf δ hδ h] with i hi
  rw [dist_comm, Real.dist_eq, Card.avg, Card.avg, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans_lt ?_
  calc
  _ ≤ (c i).avg (fun k => |wt i k|) * δ := by
    rw [Card.avg, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg ((hc i).nn _), mul_assoc]
    gcongr
    · exact (hc i).nn _
    · exact (hi k).le
  _ < (|B|+1) * δ := by
    gcongr; exact (H i).trans_lt ((le_abs_self B).trans_lt (lt_add_one _))
  _ = ε := mul_div_cancel₀ _ (by positivity)

lemma replace (hc : ∀ i, (c i).Legal) (f : Triple → ℝ) (hf : Continuous f) {r}
    (ht : Tendsto (fun i => (c i).avg (fun k => f ((c i).t k))) L (𝓝 r)) :
    Tendsto (fun i => (c i).avg (fun k => f (dots (τ (tag i k))))) L (𝓝 r) := by
  have H (i) : (c i).avg (fun _ => |(1:ℝ)|) ≤ 1 := by simp [Card.avg,(hc i).mass]
  simpa only [one_mul] using h.transfer hc f hf (fun _ _ => 1)
    ⟨_,H⟩ (r := r) (by simpa)

lemma covariance (hc : ∀ i, (c i).Legal) (x y) :
    Tendsto (fun i => (c i).avg (fun k => diag ((c i).g k) x * diag (dots (τ (tag i k))) y))
      L (𝓝 (a * dotProduct x y ^ 2)) := by
  refine h.transfer hc (fun z => diag z y) (by unfold diag form; fun_prop)
    (fun i k => diag ((c i).g k) x) ?_ (h.cross x y)
  obtain ⟨B,hB⟩ := h.fourth
  have step (i j) (z : ℝ) :
      (c i).avg (fun k => |(c i).g k j * z * z|) ≤ (1+B)*z^2 := by
    simp only [mul_assoc, ← sq, abs_mul, abs_of_nonneg (sq_nonneg z)]
    rw [Card.avg]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    gcongr
    calc
    _ ≤ ∑ k, (c i).r k * (1 + ((c i).g k j)^4) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by
        generalize (c i).g k j = t
        rw [abs_le]; constructor <;>
          nlinarith [sq_nonneg (t+1), sq_nonneg (t-1), sq_nonneg (t^2-1/2)])
        ((hc i).nn _)
    _ ≤ _ := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, (hc i).mass]
      gcongr; exact hB i j
  use (1+B)*(x 0)^2 + (1+B)*(x 1)^2 + (1+B)*(x 0+x 1)^2
  intro i
  refine le_trans ?_ (add_le_add (add_le_add (step i 0 _) (step i 1 _)) (step i 2 _))
  simp only [Card.avg, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)) ((hc i).nn _)

end Etching

lemma etch {B : Bank} {a : ℝ} (h : Result B a) :
    ∃ (Λ : Type) (_ : Fintype Λ) (τ : BaseToll Λ) (J : Type) (U : UFrame J), U.CI ∧
      ∃ (c : J → Card), (∀ i, ∃ X ∈ B, c i ∈ X) ∧ ∃ tag, Etching U.f c a τ tag := by
  obtain ⟨I,L,hn,c,m,tgt,placed,K,fourth,z,close⟩ := h
  let Λ := Fin 3 → Set.Icc (-⌈K⌉) ⌈K⌉
  let τ : BaseToll Λ := fun v => !![(v 0).1 + (v 2).1, (v 2).1; (v 2).1, (v 1).1 + (v 2).1]
  have represent (i k) : ∃ v, dots (τ v) = m i k := by
    choose w hw using (z i k).1
    have b (j) : |w j| ≤ ⌈K⌉ := by
      have e := ((norm_le_pi_norm (m i k) j).trans (z i k).2).trans (Int.le_ceil _)
      rw [← hw j, Real.norm_eq_abs] at e
      exact_mod_cast e
    refine ⟨fun j => ⟨w j,abs_le.mp (b j)⟩,?_⟩
    funext j
    fin_cases j <;> simp [dots, τ, hw]
  choose tag htag using represent
  have et : Etching L c a τ tag := {
    tgt with
    fourth := ⟨_,fourth⟩
    symm := fun v => by
      unfold Matrix.IsSymm; ext i j; fin_cases i <;> fin_cases j <;> rfl
    close := by simp only [htag]; exact close }
  let V : UFrame I := ⟨Ultrafilter.of L⟩
  let U := V.prod UFrame.omega
  let f := (V.prodFst UFrame.omega).toFun
  have hf : Tendsto f U.f L :=
    (V.prodFst UFrame.omega).tendsto.mono_right (Ultrafilter.of_le _)
  exact ⟨Λ, inferInstance, τ, _, U, inferInstance, c ∘ f, fun i => placed _, _, et.re hf⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
