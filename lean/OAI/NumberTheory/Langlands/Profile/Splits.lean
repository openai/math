module

public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Profile refinement

`Splits` is a separator condition on a domain of profiles. On such a domain one
can reason by refinement into arbitrarily thin increments (`Splits.induction`).
The statement uses transitive relations rather than materializing chains or
summing over finite partitions.

Used e.g. in Paper 2, Lemma fc:M:filtration and Proposition fc:M:jets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Profile
open Function Filter Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

/-- Localized clips. It suffices that a separator clip any increment in the domain back
into the domain; it need not itself be in the domain. -/
def Splits (D : Profile G → Prop) : Prop :=
  ∀ z : TimeGroup G, ∀ U ∈ 𝓝 z, ∀ t : ℝ, 0 < t →
    ∃ q : Profile G, support q ⊆ U ∧
      (∀ x, q x ≤ t) ∧ (∀ᶠ x in 𝓝 z, q x = t) ∧
      ∀ ⦃a b⦄, D a → D b → a ≤ b → D (a ⊔ b ⊓ q)

variable {D : Profile G → Prop}

theorem Splits.restrict (h : Splits D) (P : Profile G → Prop)
    (hP : ∀ ⦃a b c⦄, a ≤ b → b ≤ c → P a → P c → P b) :
    Splits (fun a => D a ∧ P a) := by
  intro z U hU t ht
  obtain ⟨q, h₁, h₂, h₃, hq⟩ := h z U hU t ht
  exact ⟨q, h₁, h₂, h₃, fun _ _ ha hb hab =>
    ⟨hq ha.1 hb.1 hab, hP le_sup_left (sup_le hab inf_le_left) ha.2 hb.2⟩⟩

/-- Forward induction over a single increment. The local hypothesis is only needed
on its closed support. -/
theorem Splits.step (h : Splits D) {a b : Profile G}
    (ha : D a) (hb : D b) (hab : a ≤ b) (P : Profile G → Prop)
    (base : P a)
    (step : ∀ z ∈ tsupport (b - a), ∃ U ∈ 𝓝 z, ∃ η : ℝ, 0 < η ∧
      ∀ c d, D c → D d → a ≤ c → c ≤ d → d ≤ b →
        support (d - c) ⊆ U → (∀ x, (d - c) x ≤ η) → P c → P d) :
    P b := by
  let K := tsupport (b - a)
  have hK : IsCompact K := (b - a).hasCompactSupport
  let Ready (c : Profile G) := D c ∧ a ≤ c ∧ c ≤ b ∧ P c
  let F (s : Set (TimeGroup G)) :=
    ∀ c, Ready c → ∃ d, Ready d ∧ c ≤ d ∧ ∀ x ∈ s, b x ≤ d x
  suffices main : F K by
    obtain ⟨d, hd, -, hdK⟩ := main a ⟨ha, le_rfl, hab, base⟩
    have : b = d := by
      refine le_antisymm (fun x => ?_) hd.2.2.1
      by_cases hx : b x ≤ a x
      · exact hx.trans (hd.2.1 x)
      · apply hdK
        apply subset_tsupport
        simp only [mem_support, sub_apply]
        exact (lt_of_lt_of_le (sub_pos.mpr (lt_of_not_ge hx)) le_sup_left).ne'
    rw [this]
    exact hd.2.2.2
  refine hK.induction_on (p := F) ?_ ?_ ?_ ?_
  · exact fun c hc => ⟨c, hc, le_rfl, by simp⟩
  · intro s t hst ht c hc
    obtain ⟨d, hd, hcd, hdt⟩ := ht c hc
    exact ⟨d, hd, hcd, fun x hx => hdt x (hst hx)⟩
  · intro s t hs ht c hc
    obtain ⟨d, hd, hcd, hds⟩ := hs c hc
    obtain ⟨e, he, hde, het⟩ := ht d hd
    exact ⟨e, he, hcd.trans hde,
      fun x hx => hx.elim (fun hx => (hds x hx).trans (hde x)) (het x)⟩
  intro z hz
  obtain ⟨U, hU, η, hη, step'⟩ := step z hz
  -- Stack small increments on successively smaller neighborhoods.
  have tower (n : ℕ) : ∃ s ∈ 𝓝 z,
      ∀ c, Ready c → ∃ d, Ready d ∧ c ≤ d ∧ ∀ x ∈ s, b x ⊓ (n * η) ≤ d x := by
    induction n with
    | zero =>
      exact ⟨Set.univ, univ_mem, fun c hc => ⟨c, hc, le_rfl, fun x _ =>
        inf_le_of_right_le (by simp only [Nat.cast_zero, zero_mul, nonneg_apply])⟩⟩
    | succ n ih =>
      obtain ⟨s, hs, ih'⟩ := ih
      rw [Nat.cast_succ, add_mul, one_mul]
      obtain ⟨q, hqS, hq, hqz, hqD⟩ := h z (U ∩ s) (inter_mem hU hs) (n * η + η) (by positivity)
      refine ⟨_, hqz, fun c hc => ?_⟩
      obtain ⟨d, hd, hcd, hds⟩ := ih' c hc
      let e := d ⊔ b ⊓ q
      have hde : d ≤ e := le_sup_left
      have heb : e ≤ b := sup_le hd.2.2.1 inf_le_left
      have he : D e := hqD hd.1 hb hd.2.2.1
      have hsupp : support (e - d) ⊆ U ∩ s := by
        intro x hx
        apply hqS
        intro heq
        apply hx
        rw [sub_apply, sup_eq_right]
        exact sub_nonpos.mpr (sup_le le_rfl
          (inf_le_of_right_le (heq ▸ d.nonneg_apply x)))
      refine ⟨e, ⟨he, hd.2.1.trans hde, heb, step' d e hd.1 he hd.2.1 hde heb
        (hsupp.trans Set.inter_subset_left) ?_ hd.2.2.2⟩, hcd.trans hde, ?_⟩
      · intro x
        by_cases hx : (e - d) x = 0
        · exact hx.trans_le hη.le
        · have hh := inf_le_iff.mp (hds x (hsupp hx).2)
          rw [sub_apply, sup_le_iff, sub_le_iff_le_add']
          refine ⟨sup_le (le_add_of_nonneg_right hη.le) ?_, hη.le⟩
          exact hh.elim
            (fun h => inf_le_of_left_le (h.trans (le_add_of_nonneg_right hη.le)))
            (fun h => inf_le_of_right_le ((hq x).trans (add_le_add_left h η)))
      · intro x hx
        change q x = _ at hx
        rw [← hx]
        exact le_sup_right
  obtain ⟨C, hC⟩ := b.bdd
  obtain ⟨n, hn⟩ := exists_nat_gt (C / η)
  obtain ⟨s, hs, ht⟩ := tower n
  refine ⟨s, mem_nhdsWithin_of_mem_nhds hs, fun c hc => ?_⟩
  obtain ⟨d, hd, hcd, hds⟩ := ht c hc
  refine ⟨d, hd, hcd, fun x hx => ?_⟩
  have hx' : b x ≤ C := by simpa only [norm_apply] using hC x
  exact (inf_eq_left.mpr (hx'.trans ((div_lt_iff₀ hη).mp hn).le)).symm.trans_le (hds x hx)

/-- A transitive increment relation which holds locally (small support and height) holds
on the whole domain. No global uniformity in the support center is required. -/
theorem Splits.induction [Nonempty G] (h : Splits D)
    (P : Profile G → Profile G → Prop)
    (trans : ∀ a b c, D a → D b → D c → a ≤ b → b ≤ c → P a b → P b c → P a c)
    (small : ∀ z : TimeGroup G, ∃ U ∈ 𝓝 z, ∃ η : ℝ, 0 < η ∧
      ∀ c d, D c → D d → c ≤ d → support (d - c) ⊆ U → (∀ x, (d - c) x ≤ η) → P c d)
    {a b} (ha : D a) (hb : D b) (hab : a ≤ b) : P a b := by
  refine h.step ha hb hab (P a) ?_ fun z _ => ?_
  · obtain ⟨_, _, _, hη, hp⟩ := small (Classical.ofNonempty)
    apply hp a a ha ha le_rfl
    · simp [coe_zero]
    · simpa using hη.le
  · obtain ⟨U, hU, η, hη, hp⟩ := small z
    exact ⟨U, hU, η, hη, fun c d hc hd hac hcd _ hs ht hpc =>
      trans a c d ha hc hd hac hcd hpc (hp c d hc hd hcd hs ht)⟩

variable [LocallyCompactSpace G] [T2Space G] [BorelSpace G]

set_option backward.isDefEq.respectTransparency.types false in
theorem splits_all : Splits (G := G) (fun _ => True) := by
  intro z U hU t ht
  obtain ⟨s, hcs, hz, hu⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  have hs := hcs.isClosed
  refine ⟨strip hs.measurableSet hcs.closure ⟨t, ht.le⟩, ?_, ?_, ?_, fun _ _ _ _ _ => trivial⟩
  · intro x hx
    have : x ∈ s := by
      by_contra hn
      exact hx (by rw [coe_strip, Set.indicator_of_notMem hn])
    exact interior_subset (hu this)
  · intro x
    simp only [coe_strip]
    exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => ht.le)
  · filter_upwards [mem_interior_iff_mem_nhds.mp hz] with x hx
    rw [coe_strip, Set.indicator_of_mem hx]
    rfl

end OAI.NumberTheory.Langlands.Profile
