module

public import OAI.NumberTheory.Langlands.Price.RiseDef
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Properties and limits from vertical rise
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Rise

open Filter Topology

variable {C : TriCat.{0}} {P : ℝ → Price C} {K : ℝ} (h : Rise P K)

include h in
theorem weaken {L} (hL : K ≤ L) : Rise P L where
  K_nonneg := h.K_nonneg.trans hL
  mono := h.mono
  charge _ _ a b X := (h.charge a b X).trans (by gcongr)
  test _ _ a b p X := (h.test a b p X).trans (by gcongr)
  speed _ _ u a b c X := (h.speed a b c X).trans (by
    have := (P u).mass_nonneg X
    gcongr)

include h in
theorem congr {Q : ℝ → Price C} (hQ : ∀ t, 0 < t → P t = Q t) : Rise Q K where
  K_nonneg := h.K_nonneg
  mono _ _ a b X := by rw [← hQ _ a, ← hQ _ (a.trans_le b)]; exact h.mono a b X
  charge _ _ a b X := by rw [← hQ _ a, ← hQ _ (a.trans_le b)]; exact h.charge a b X
  test _ _ a b p X := by rw [← hQ _ a, ← hQ _ (a.trans_le b)]; exact h.test a b p X
  speed _ _ _ a b c X := by
    rw [← hQ _ a, ← hQ _ (a.trans_le b), ← hQ _ (a.trans_le (b.trans c))]
    exact h.speed a b c X

section
variable (B : Price C)
include h

theorem tendsto_mass (X : C) :
    Tendsto (fun t => (P t).mass X) (𝓝[>] 0) (𝓝 ((bank P B K).mass X)) := by
  have hi : MonotoneOn (fun t => (P t).mass X) (Set.Ioi 0) :=
    fun _ hs _ _ hst => h.mono hs hst X
  have ht := hi.tendsto_nhdsGT ⟨0, by rintro _ ⟨t, _, rfl⟩; exact mass_nonneg _ _⟩
  simp only [bank, ht.limUnder_eq]
  exact ht

theorem mass_le {t} (ht : 0 < t) (X : C) : (bank P B K).mass X ≤ (P t).mass X :=
  le_of_tendsto (h.tendsto_mass B X) (by
    filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    exact h.mono hs.1 hs.2 X)

private theorem tendsto_test {E : Type*} [MetricSpace E] [CompleteSpace E] [Nonempty E]
    (X : C) (f : ℝ → E)
    (hf : ∀ {s t}, 0 < s → s ≤ t → dist (f t) (f s) ≤
      K * Real.sqrt ((P t).mass X * ((P t).mass X - (P s).mass X))) :
    Tendsto f (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) f)) := by
  apply tendsto_nhds_limUnder
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  have hm := h.tendsto_mass (P 1) X
  have ht := (hm.mul (hm.sub_const ((bank P (P 1) K).mass X))).sqrt.const_mul K
  simp only [sub_self, mul_zero, Real.sqrt_zero] at ht
  obtain ⟨t, ht, ht'⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
      (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  refine ⟨Metric.ball (f t) (ε/2), ?_, fun x hx y hy => by
    rw [Metric.mem_ball] at hx hy
    linarith [dist_triangle_right x y (f t)]⟩
  rw [mem_map]
  filter_upwards [Ioc_mem_nhdsGT ht] with s hs
  rw [Set.mem_preimage, Metric.mem_ball, dist_comm]
  apply (hf hs.1 hs.2).trans_lt
  refine lt_of_le_of_lt ?_ ht'
  have := h.K_nonneg
  have := (P t).mass_nonneg X
  gcongr
  exact h.mass_le _ hs.1 _

theorem tendsto_Z (X : C) :
    Tendsto (fun t => (P t).Z X) (𝓝[>] 0) (𝓝 ((bank P B K).Z X)) :=
  tendsto_test h X _ (by intro _ _ hs hst; rw [dist_eq_norm]; exact h.charge hs hst X)

theorem tendsto_r (p : ℝ) (X : C) :
    Tendsto (fun t => (P t).r p X) (𝓝[>] 0) (𝓝 ((bank P B K).r p X)) :=
  tendsto_test h X _ (by intro _ _ hs hst; rw [Real.dist_eq]; exact h.test hs hst p X)

theorem fits {t} (ht : 0 < t) (hd : B.Disp (P t) K) : (bank P B K).Fits (P t) where
  disp := hd
  mass := h.mass_le B ht
  charge X := by
    apply le_of_tendsto_of_tendsto
      (tendsto_const_nhds.sub (h.tendsto_Z B X)).norm
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul
        (tendsto_const_nhds.sub (h.tendsto_mass B X))).sqrt)
    filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    exact h.charge hs.1 hs.2 X
  test p X := by
    apply le_of_tendsto_of_tendsto
      (tendsto_const_nhds.sub (h.tendsto_r B p X)).abs
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul
        (tendsto_const_nhds.sub (h.tendsto_mass B X))).sqrt)
    filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    exact h.test hs.1 hs.2 p X

theorem speed_zero {t u} (ht : 0 < t) (hu : t ≤ u) (X : C) :
    u*((P t).mass X - (bank P B K).mass X) ≤ K*t*(P u).mass X := by
  have idt : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h' := le_of_tendsto_of_tendsto
    ((idt.const_sub u).mul ((h.tendsto_mass B X).const_sub ((P t).mass X)))
    (((idt.const_sub t).const_mul K).mul_const ((P u).mass X))
  simp only [sub_zero] at h'
  apply h'
  filter_upwards [Ioc_mem_nhdsGT ht] with s hs
  exact h.speed hs.1 hs.2 hu X

theorem approx {good : Price C → Prop}
    (hd : ∀ᶠ t in 𝓝[>] 0, B.Disp (P t) K) (hg : ∀ᶠ t in 𝓝[>] 0, good (P t)) :
    (bank P B K).Approx good := by
  intro S hS ε hε
  have hm : ∀ᶠ t in 𝓝[>] 0, ∀ X ∈ S, (P t).mass X ≤ (bank P B K).mass X + ε := by
    apply hS.eventually_all.mpr
    exact fun X _ => (h.tendsto_mass B X).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ hε))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hd', hg', hm'⟩ := (hpos.and (hd.and (hg.and hm))).exists
  exact ⟨_, hg', h.fits B ht hd', hm'⟩

/-- The boundary price, in delayed form. -/
@[expose] def delay (h : Rise P K) (B : Price C)
    (hd : ∀ᶠ t in 𝓝[>] 0, B.Disp (P t) K) : DelayedPrice C where
  toDelayData := bank P B K
  K_nonneg := h.K_nonneg
  approx := h.approx B hd (Eventually.of_forall (fun _ => trivial))

end

/-! ### Multiple axes -/

theorem const (B : Price C) : Rise (fun _ => B) 0 where
  K_nonneg := le_rfl
  mono _ _ _ _ _ := le_rfl
  charge := by simp
  test := by simp
  speed := by simp

private theorem sum_bound {x y z a b k l : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (ha : a ≤ k * Real.sqrt (y * (y-x)))
    (hb : b ≤ l * Real.sqrt (z * (z-y))) :
    b+a ≤ (k+l) * Real.sqrt (z * (z-x)) := by
  have := hx.trans hxy
  have := (hx.trans hxy).trans hyz
  rw [add_comm b, add_mul]
  apply (add_le_add ha hb).trans
  gcongr

theorem diagonal₂ {Q : ℝ → ℝ → Price C} {L : ℝ}
    (h₁ : ∀ t, 0 < t → Rise (fun s => Q s t) K)
    (h₂ : ∀ s, 0 < s → Rise (fun t => Q s t) L) :
    Rise (fun t => Q t t) (K+L) where
  K_nonneg := add_nonneg (h₁ 1 one_pos).K_nonneg (h₂ 1 one_pos).K_nonneg
  mono s t hs hst X :=
    ((h₁ s hs).mono hs hst X).trans ((h₂ t (hs.trans_le hst)).mono hs hst X)
  charge s t hs hst X := by
    have a := h₁ s hs
    have b := h₂ t (hs.trans_le hst)
    apply (norm_sub_le_norm_sub_add_norm_sub _ ((Q t s).Z X) _).trans
    exact sum_bound (mass_nonneg _ _) (a.mono hs hst X) (b.mono hs hst X)
      a.K_nonneg b.K_nonneg (a.charge hs hst X) (b.charge hs hst X)
  test s t hs hst p X := by
    have a := h₁ s hs
    have b := h₂ t (hs.trans_le hst)
    apply (abs_sub_le _ ((Q t s).r p X) _).trans
    exact sum_bound (mass_nonneg _ _) (a.mono hs hst X) (b.mono hs hst X)
      a.K_nonneg b.K_nonneg (a.test hs hst p X) (b.test hs hst p X)
  speed s t u hs hst htu X := by
    have ht := hs.trans_le hst
    have hu := ht.trans_le htu
    have hk := (h₁ s hs).K_nonneg
    have hl := (h₂ t ht).K_nonneg
    rw [← sub_add_sub_cancel ((Q t t).mass X) ((Q t s).mass X), mul_add, add_comm, add_mul, add_mul]
    refine add_le_add (((h₁ s hs).speed hs hst htu X).trans ?_)
      (((h₂ t ht).speed hs hst htu X).trans ?_)
    · gcongr
      exact (h₂ u hu).mono hs (hst.trans htu) X
    · gcongr
      exact (h₁ u hu).mono ht htu X

open Function

theorem diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : (ι → ℝ) → Price C}
    (h : ∀ a, (∀ j, 0 < a j) → ∀ i, Rise (fun t => Q (update a i t)) K) :
    Rise (fun t => Q (fun _ => t)) (Fintype.card ι * K) := by
  suffices ∀ (s : Finset ι) (a : ι → ℝ), (∀ j, 0 < a j) →
      Rise (fun t => Q (s.piecewise (fun _ => t) a)) (s.card * K) from
    by simpa using this Finset.univ (fun _ => 1) (fun _ => one_pos)
  intro s
  induction s using Finset.induction_on with
  | empty => intro a _; simpa using const (Q a)
  | @insert i s hi ih =>
    intro a ha
    simp only [Finset.piecewise_insert, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    apply diagonal₂ (Q := fun u t => Q (update (s.piecewise (fun _ => u) a) i t))
    · intro t ht
      apply (ih (update a i t) (by intro j; by_cases j = i <;> simp_all)).congr
      intro u _
      congr 1
      funext j
      by_cases j = i <;> simp [*, Finset.piecewise]
    · intro u hu
      apply h
      intro j
      by_cases j ∈ s <;> simp [*, Finset.piecewise]

end OAI.NumberTheory.Langlands.Price.Rise
