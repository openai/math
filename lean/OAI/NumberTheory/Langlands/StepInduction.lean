module

public import OAI.NumberTheory.Langlands.RectangularProfile

/-!
# Step-profile induction along disjoint bars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Set TimeGroup

/-- To establish `P a b` for every nonempty left-open, right-closed interval `(a,b]`,
it suffices to treat short intervals avoiding finitely many cuts in their interiors.
Assumes closed under concatenation. -/
theorem _root_.OAI.NumberTheory.Langlands.concat_short {P : ℝ → ℝ → Prop} {s : Set ℝ} (hs : s.Finite)
    {d : ℝ} (hd : 0 < d)
    (split : ∀ a b c, a < b → b < c → P a b → P b c → P a c)
    (short : ∀ a b, a < b → b-a < d → (∀ t ∈ s, t ∉ Ioo a b) → P a b) :
    ∀ a b, a < b → P a b := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    suffices aux : ∀ (n : ℕ) a b, a < b → b-a < n*d → P a b by
      intro a b h
      obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/d)
      exact aux n a b h ((div_lt_iff₀ hd).mp hn)
    intro n
    induction n with
    | zero =>
      intros
      simp only [Nat.cast_zero] at *
      linarith
    | succ n ih =>
      intro a b h h'
      by_cases hle : b - a < d
      · exact short a b h hle (by simp)
      rw [Nat.cast_succ] at h'
      obtain ⟨x, hx, hx'⟩ := exists_between
        (show max a (b - n*d) < a+d from max_lt (by linarith) (by linarith))
      obtain ⟨ha, hb⟩ := max_lt_iff.mp hx
      have hxb : x < b := by linarith
      exact split a x b ha hxb (short _ _ ha (by linarith) (by simp))
        (ih x b hxb (by linarith))
  | @insert t s _ _ ih =>
    refine ih ?_
    intro a b h h' hf
    by_cases ht : t ∈ Ioo a b
    · obtain ⟨ha, hb⟩ := ht
      refine split a t b ha hb (short _ _ ha (by linarith) ?_) (short _ _ hb (by linarith) ?_)
      · rintro u (rfl | hu) hmem
        · exact lt_irrefl _ hmem.2
        exact hf u hu ⟨hmem.1, hmem.2.trans hb⟩
      · rintro u (rfl | hu) hmem
        · exact lt_irrefl _ hmem.1
        exact hf u hu ⟨ha.trans hmem.1, hmem.2⟩
    · exact short a b h h' <| by rintro u (rfl | hu); exact ht; exact hf u hu

variable {G : Type*} [Finite G] [TopologicalSpace G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {ι : Type*} [Finite ι]

/-- Induction for simultaneous profiles. In the join step, at least one piece
is zero at each point (for all profile indices together). In the short bar step,
values can be taken from the right endpoint, assuming constant there.
For a variant, include pointwise bounds or `Step` in the predicate. -/
theorem step_induction_family (P : (ι → Profile G) → Prop) {x : ι → Profile G}
    (hx : ∀ i, (x i).Step) {d : ℝ} (hd : 0 < d)
    (zero : P 0)
    (bar : ∀ a b : ℝ, a < b → b-a < d → ∀ g : G,
      (∀ i z, z ∈ rect a b {g} → x i z = x i (Multiplicative.ofAdd b, g)) →
      P (fun i => colored a b {g} (x i (Multiplicative.ofAdd b, g))))
    (join : ∀ y v : ι → Profile G, (∀ z, (∀ i, y i z = 0) ∨ ∀ i, v i z = 0) →
      P y → P v → P (y ⊔ v)) : P x := by
  classical
  let cut (s : Set (TimeGroup G)) (h : MeasurableSet s) := fun i => (x i).restrict h
  have combine {s t u : Set (TimeGroup G)} {hs ht hu} (hd : Disjoint s t) (he : u = s ∪ t)
      (ps : P (cut s hs)) (pt : P (cut t ht)) : P (cut u hu) := by
    subst u
    have eq : cut (s ∪ t) hu = cut s hs ⊔ cut t ht := by
      ext i z
      simp only [cut, Pi.sup_apply, sup_apply, coe_restrict]
      by_cases h₁ : z ∈ s <;> by_cases h₂ : z ∈ t <;> simp [h₁, h₂]
    rw [eq]
    refine join _ _ (fun z => ?_) ps pt
    by_cases hz : z ∈ s
    · right
      simp [cut, disjoint_left.mp hd hz]
    · left
      simp [cut, hz]

  let part (g : G) (a b : ℝ) := cut (rect a b {g}) (measurableSet_rect (.of_discrete))
  have good (g : G) : ∀ a b, a < b → P (part g a b) := by
    have h : Langlands.Step (fun t i => x i (Multiplicative.ofAdd t, g)) :=
      StepOn.pi (fun i => (hx i).section_step g)
    obtain ⟨s, hs, hc⟩ := h
    refine concat_short hs hd ?_ ?_
    · intro a b c hab hbc pab pbc
      apply combine _ _ pab pbc
      · exact disjoint_left.mpr fun _ hz hz' => hz'.1.1.not_ge hz.1.2
      · ext z
        simp only [mem_union, mem_rect, ← or_and_right]
        rw [← mem_union, Ioc_union_Ioc_eq_Ioc hab.le hbc.le]
    · intro a b hab hb hf
      have he : ∀ i z, z ∈ rect a b {g} → x i z = x i (Multiplicative.ofAdd b, g) := by
        rintro i ⟨x', g'⟩ ⟨⟨hx, hx'⟩, hg⟩
        obtain rfl : g' = g := hg
        have same : SameCell s x'.toAdd b := fun t ht =>
          ⟨fun h => le_of_not_gt fun h' => hf t ht ⟨hx.trans_le h, h'⟩, hx'.trans⟩
        exact congrFun (hc (mem_univ _) (mem_univ _) same) i
      have eq : part g a b = fun i => colored a b {g} (x i (Multiplicative.ofAdd b, g)) := by
        ext i z
        simp only [part, cut, coe_restrict, colored, coe_bar]
        by_cases hz : z ∈ rect a b {g}
        · simp only [indicator_of_mem hz, max_eq_left (nonneg_apply ..), he i z hz]
        · simp only [indicator_of_notMem hz]
      rw [eq]
      exact bar a b hab hb g he
  let S := (fun z : TimeGroup G => z.1.toAdd) '' (⋃ i, tsupport (x i))
  have hS : IsCompact S :=
    (isCompact_iUnion fun i => (x i).hasCompactSupport).image continuous_fst
  obtain ⟨a, ha⟩ := hS.bddBelow
  obtain ⟨b, hb⟩ := hS.bddAbove
  let c := a - 1
  let d := max a b
  have hcd : c < d := (sub_lt_self _ one_pos).trans_le (le_max_left _ _)
  let pieces (s : Set G) := cut (rect c d s) (measurableSet_rect (.of_discrete))
  have eq : pieces .univ = x := by
    ext i z
    simp only [pieces, cut, coe_restrict]
    by_cases hz : x i z = 0
    · simp [indicator, hz]
    · have hz' : z.1.toAdd ∈ S :=
        ⟨z, mem_iUnion.mpr ⟨i, subset_tsupport _ hz⟩, rfl⟩
      apply indicator_of_mem
      exact ⟨⟨(sub_lt_self _ one_pos).trans_le (ha hz'),
        (hb hz').trans (le_max_right _ _)⟩, trivial⟩
  rw [← eq]
  suffices ∀ s : Set G, s.Finite → P (pieces s) from this _ finite_univ
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    have : pieces ∅ = 0 := by ext; simp [pieces, cut, indicator]
    rwa [this]
  | @insert g s hg _ ih =>
    apply combine _ _ (good g c d hcd) ih
    · exact disjoint_left.mpr fun z hz hz' => hg (mem_singleton_iff.mp hz.2 ▸ hz'.2)
    · ext z
      simp only [mem_rect, mem_insert_iff, mem_union, mem_singleton_iff, and_or_left]

theorem Step.induction {x : Profile G} (hx : x.Step) (P : Profile G → Prop) {d : ℝ} (hd : 0 < d)
    (zero : P 0)
    (bar : ∀ a b : ℝ, a < b → b-a < d → ∀ g : G,
      (∀ z, z ∈ rect a b {g} → x z = x (Multiplicative.ofAdd b, g)) →
      P (colored a b {g} (x (Multiplicative.ofAdd b, g))))
    (join : ∀ y v : Profile G, y.Step → v.Step → y ≤ x → v ≤ x →
      (∀ z, y z = 0 ∨ v z = 0) → P y → P v → P (y ⊔ v)) : P x := by
  have hz : (0 : Profile G) ≤ x := x.nonneg
  refine (step_induction_family (ι := Unit) (fun y => (y ()).Step ∧ y () ≤ x ∧ P (y ()))
    (x := fun _ => x) (fun _ => hx) hd ⟨.zero,hz,zero⟩ ?_ ?_).2.2
  · intro a b hab hb g he
    refine ⟨step_bar .., fun z => ?_, bar a b hab hb g (he ())⟩
    simp only [colored, coe_bar, max_eq_left (x.nonneg_apply _)]
    by_cases hz : z ∈ rect a b {g}
    · rw [indicator_of_mem hz]
      exact (he () z hz).ge
    · rw [indicator_of_notMem hz]
      exact x.nonneg z
  · rintro y v h ⟨hy,hy',py⟩ ⟨hv,hv',pv⟩
    exact ⟨hy.sup hv, sup_le hy' hv', join _ _ hy hv hy' hv'
      (fun z => (h z).imp (· ()) (· ())) py pv⟩

end OAI.NumberTheory.Langlands.Profile
