module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Turret

/-!
# Turret diagonal pressures

P4 `peak:tester`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Filter
open scoped Topology

namespace Turret
variable {I X : Type} (R : Turret)

/-- A localized assay data at year layer. X may simply be the entire
space of data on years; require the ability to paste layers. -/
structure Assay (R : Turret) (I X : Type) where
  test (t : R.T) (k : ℕ) (j : ℚ) (x : X) : Prop
  cost (t : R.T) (k : ℕ) (j : ℚ) (x : X) : I → ℝ
  mix (x : R.T → X) : ∃ z : X, ∀ t k j,
    test t k j (x t) → test t k j z ∧ cost t k j z = cost t k j (x t)

namespace Assay
variable {R} (A : Assay R I X) (V : UFrame I)

def Cheap (k : R.T → ℕ) (a : R.Aperture) :=
  ∀ x, (∀ᶠ t in R.U.f, A.test t (k t) (a.seq t) x) →
    Tendsto (fun y => A.cost y.1 (k y.1) (a.seq y.1) x y.2) (R.frame V).f (𝓝 0)

/-- Fixed-aperture estimate is uniform even over possible tests layer-wise. -/
theorem pressure {k a} (h : A.Cheap V k a) {S : Set ℝ} (hs : S ∈ 𝓝 (0 : ℝ)) :
    ∀ᶠ t in R.U.f, ∀ x, A.test t (k t) (a.seq t) x →
      ∀ᶠ i in V.f, A.cost t (k t) (a.seq t) x i ∈ S := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact .of_forall fun _ x => isEmptyElim x
  | inr _ =>
    rw [UFrame.eventually_forall]
    intro x
    by_cases g : ∀ᶠ t in R.U.f, A.test t (k t) (a.seq t) (x t)
    · obtain ⟨z,zx⟩ := A.mix x
      have e := (h z (g.mono fun t p => (zx _ _ _ p).1)).eventually_mem hs
      rw [UFrame.eventually_prod] at e
      filter_upwards [e] with t ht p
      rw [← (zx _ _ _ p).2]
      exact ht
    · rw [← Ultrafilter.eventually_not] at g
      exact g.mono fun _ p q => (p q).elim

/-- Diagonal estimate localized at a central aperture. -/
theorem cheap (b : ℝ)
    (h : ∃ K ∈ 𝓝 b, ∀ᶠ n in atTop, ∀ a : R.Aperture, Drift.limitHom _ a ∈ K →
      A.Cheap V (fun _ => n) a) :
    ∀ᶠ k in R.slow, ∀ a : R.Aperture, Drift.limitHom _ a = b → A.Cheap V k a := by
  obtain ⟨K,kn,h⟩ := h
  obtain ⟨J,⟨jn,jc⟩,jk⟩ := (compact_basis_nhds b).mem_iff.mp kn
  let S (m : ℕ) := Metric.ball (0 : ℝ) (1 / (m + 1 : ℝ))
  have p : ∀ᶠ k in R.slow, ∀ m, ∀ᶠ t in R.U.f, ∀ j : ℚ, (j:ℝ) ∈ J →
      ∀ x, A.test t (k t) j x → ∀ᶠ i in V.f, A.cost t (k t) j x i ∈ S m := by
    rw [eventually_countable_forall]
    intro m
    apply R.drift jc (P := fun n t j => ∀ x, A.test t n j x →
      ∀ᶠ i in V.f, A.cost t n j x i ∈ S m)
    filter_upwards [h] with n hn a ha
    exact A.pressure V (hn a (jk ha))
      (Metric.nhds_basis_ball_inv_nat_succ.mem_of_mem trivial)
  refine p.mono ?_
  rintro k hk a rfl x g
  rw [Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff]
  intro m _
  rw [UFrame.eventually_prod]
  filter_upwards [hk m,g,(Drift.tendsto a).eventually_mem jn] with t ht xt jt
  exact ht _ jt x xt

end Assay

/-- Slow refinements on product years are eventually slow refinements from the outer filter
alone, in the sense of satisfying the same tail predicates. Indeed we may insist they lie
below an outer-dependent finite bound. -/
theorem outerCap (V : UFrame I) {P : (R.T → ℕ) → Prop} (h : ∀ᶠ k in R.slow, P k) :
    ∃ m, Tendsto m (R.frame V).f atTop ∧ ∀ k, Tendsto k (R.frame V).f atTop →
      k ≤ᶠ[(R.frame V).f] m → ∃ d, P d ∧ k =ᶠ[(R.frame V).f] d ∘ Prod.fst := by
  obtain ⟨m,l,h⟩ := h
  refine ⟨m ∘ Prod.fst,tendsto_atTop.mpr fun n =>
    (UFrame.eventually_prod _).mpr ((tendsto_atTop.mp l n).mono fun _ g => .of_forall fun _ => g),
    ?_⟩
  intro k kl km
  let Bound t := ∀ᶠ i in V.f, k (t,i) ≤ m t
  have b : ∀ᶠ t in R.U.f, Bound t := km
  have c (t) : ∃ n, Bound t → ∀ᶠ i in V.f, k (t,i) = n := by
    by_cases e : Bound t
    · simp only [e, true_implies]
      by_contra! z
      have j : ∀ᶠ i in V.f, ∀ d ≤ m t, k (t,i) ≠ d :=
        (eventually_all_finite (Set.finite_Iic (m t))).mpr fun d _ =>
          z d
      obtain ⟨_,a,w⟩ := (j.and e).exists
      exact a _ w rfl
    · exact ⟨0,fun w => (e w).elim⟩
  choose d hd using c
  have g : ∀ᶠ t in R.U.f, ∀ᶠ i in V.f, k (t,i) = d t :=
    b.mono fun t p => hd t p
  refine ⟨d,h d (tendsto_atTop.mpr fun n => ?_) ?_, g⟩
  · filter_upwards [(UFrame.eventually_prod _).mp (tendsto_atTop.mp kl n),g] with t p q
    obtain ⟨i,w,e⟩ := (p.and q).exists
    exact e ▸ w
  · filter_upwards [g,b] with t p q
    obtain ⟨i,e,w⟩ := (p.and q).exists
    exact e ▸ w

end Turret
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
