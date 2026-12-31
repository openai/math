module

public import OAI.NumberTheory.Langlands.Profile.Basic

/-! Lower semicontinuous envelope (on actual representatives). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

namespace Profile

open TimeGroup

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

variable (f : Profile G)

private theorem lb_nonempty (x : TimeGroup G) : {a | ∀ᶠ y in 𝓝 x, a ≤ f y}.Nonempty :=
  ⟨0, Eventually.of_forall f.nonneg⟩

private theorem lb_bddAbove (x : TimeGroup G) : BddAbove {a | ∀ᶠ y in 𝓝 x, a ≤ f y} :=
  ⟨f x, fun a h ↦ (show ∀ᶠ y in 𝓝 x, a ≤ f y from h).self_of_nhds⟩

theorem lb_spec :
    let g := fun x ↦ sSup {a | ∀ᶠ y in 𝓝 x, a ≤ f y}
    0 ≤ g ∧ g ≤ f.toFun ∧ LowerSemicontinuous g := by
  refine ⟨fun x ↦ le_csSup (lb_bddAbove f x) (Eventually.of_forall f.nonneg),
    fun x ↦ csSup_le (lb_nonempty f x) (fun a h ↦ (show ∀ᶠ y in 𝓝 x, a ≤ f y from h).self_of_nhds), ?_⟩
  rw [lowerSemicontinuous_iff]
  intro x
  rw [lowerSemicontinuousAt_iff]
  intro a ha
  obtain ⟨b, hb, hab⟩ := (lt_csSup_iff (lb_bddAbove f x) (lb_nonempty f x)).mp ha
  change ∀ᶠ y in 𝓝 x, b ≤ f y at hb
  exact hb.eventually_nhds.mono fun y hy ↦ hab.trans_le (le_csSup (lb_bddAbove f y) hy)

variable [BorelSpace G]

/-- The greatest lower semicontinuous minorant, by neighborhood liminf. -/
def lower : Profile G where
  toFun x := sSup {a | ∀ᶠ y in 𝓝 x, a ≤ f y}
  nonneg := (lb_spec f).1
  isSignal := f.isSignal.of_norm_le_norm (lb_spec f).2.2.measurable (fun x ↦ by
    rw [Real.norm_of_nonneg ((lb_spec f).1 x), norm_apply]
    exact (lb_spec f).2.1 x)

theorem lower_le : f.lower ≤ f := (lb_spec f).2.1

theorem lowerSemicontinuous_lower : LowerSemicontinuous f.lower := (lb_spec f).2.2

variable {f} {g : Profile G} {x : TimeGroup G}

theorem lt_lower_iff {a : ℝ} :
    a < f.lower x ↔ ∃ b, a < b ∧ ∀ᶠ y in 𝓝 x, b ≤ f y :=
  (lt_csSup_iff (lb_bddAbove f x) (lb_nonempty f x)).trans
    (exists_congr fun _ ↦ and_comm)

theorem le_lower_at (hg : LowerSemicontinuousAt g x) (h : g ≤ f) :
    g x ≤ f.lower x := by
  by_contra! he
  obtain ⟨b, hb, hb'⟩ := exists_between he
  exact (lt_irrefl _ <| lt_lower_iff.mpr
    ⟨b, hb, (lowerSemicontinuousAt_iff.mp hg b hb').mono (fun y hy ↦ hy.le.trans (h y))⟩)

theorem le_lower (hg : LowerSemicontinuous g) (h : g ≤ f) :
    g ≤ f.lower :=
  fun x ↦ le_lower_at (hg x) h

@[gcongr] theorem lower_mono (h : g ≤ f) : g.lower ≤ f.lower :=
  le_lower g.lowerSemicontinuous_lower (g.lower_le.trans h)

theorem lower_apply_eq (hf : LowerSemicontinuousAt f x) : f.lower x = f x :=
  le_antisymm (f.lower_le x) (le_lower_at hf le_rfl)

theorem lower_eq (hf : LowerSemicontinuous f) : f.lower = f :=
  ext fun x ↦ lower_apply_eq (hf x)

theorem continuousAt_lower (hf : ContinuousAt f x) : ContinuousAt f.lower x := by
  rcases tendsto_order.mp hf with ⟨_, hu⟩
  refine tendsto_order.mpr ⟨lowerSemicontinuousAt_iff.mp (f.lowerSemicontinuous_lower x), ?_⟩
  rw [lower_apply_eq hf.lowerSemicontinuousAt]
  exact fun a ha ↦ (hu a ha).mono fun y hy ↦ lt_of_le_of_lt (f.lower_le y) hy

variable [Group G] [IsTopologicalGroup G] [CompactSpace G]

theorem Jordan.lower (hf : f.Jordan) : f.lower.Jordan :=
  hf.mono fun _ ↦ continuousAt_lower

theorem Jordan.lower_ae_eq (hf : f.Jordan) : f.lower.toFun =ᵐ[kappa G] f.toFun :=
  hf.mono fun _ hx ↦ lower_apply_eq hx.lowerSemicontinuousAt

end Profile

end OAI.NumberTheory.Langlands
