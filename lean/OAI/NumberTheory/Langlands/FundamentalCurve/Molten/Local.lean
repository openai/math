module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Pairing

/-!
# Localizing the contact estimate

The mixed increment criterion says the contact satisfies *exact* localization to
displacement time x. Thus for an increment living in a short band, replace the
opposite profile by its part near the matched band. A global upper bound by the wave
now gives the bound localized near x; this passes to arbitrary increments by additivity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open Langlands

open _root_.MeasureTheory Set Topology Filter

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]

def sumWave (μ : Measure (TimeGroup G)) (f g : Profile G) : ℝ :=
  ∫ z, pairing f g z ∂μ

/-- Upper bound on arbitrary increments in the first variable. -/
def Bounds (c : Profile G → Profile G → ℝ) (μ : Measure (TimeGroup G))
    (F J : Profile G) : Prop :=
  ∀ ⦃f f' g⦄, f ≤ f' → f' ≤ F → g ≤ J → c f' g - c f g ≤ sumWave μ (f'-f) g

/-- Mixed increment criterion. We use just that positive mixed increment indicates a match
in time. -/
def Here (c : Profile G → Profile G → ℝ) (x : ℝ) (F J : Profile G) : Prop :=
  ∀ ⦃f f' g g'⦄, f ≤ f' → f' ≤ F → g ≤ g' → g' ≤ J →
    c f' g - c f g < c f' g' - c f g' →
    ∃ a ∈ tsupport ((f'-f : Profile G).toFun),
    ∃ b ∈ tsupport ((g'-g : Profile G).toFun), b.1.toAdd = a.1.toAdd + x

variable {μ : Measure (TimeGroup G)} {F J : Profile G}
variable {c : Profile G → Profile G → ℝ} {x : ℝ}

section OT

omit [Group G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]

omit [BorelSpace G] in
theorem profile_support_mono {f g : Profile G} (h : f ≤ g) :
    tsupport f ⊆ tsupport g :=
  closure_mono (fun a ha => (((f.nonneg a).lt_of_ne (Ne.symm ha)).trans_le (h a)).ne')

/-- Monotonicity below F from monotonicity for time-local changes. -/
private theorem slicing (k : Profile G → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (small : ∀ f f' : Profile G, f ≤ f' → f' ≤ F →
      (∃ t : ℝ, ∀ a ∈ tsupport ((f'-f : Profile G).toFun), |a.1.toAdd - t| ≤ δ) → k f ≤ k f')
    {f f' : Profile G} (le : f ≤ f') (le' : f' ≤ F) : k f ≤ k f' := by
  classical
  let U (t : ℝ) := {a : TimeGroup G | |a.1.toAdd - t| < δ}
  have u (t) : IsOpen (U t) := isOpen_lt ((continuous_fst.toAdd.sub continuous_const).abs)
    continuous_const
  have chain (s : Finset ℝ) (f f' : Profile G) (le : f ≤ f') (le' : f' ≤ F)
      (eq : ∀ a, (∀ t ∈ s, a ∉ U t) → f a = f' a) : k f ≤ k f' := by
    induction s using Finset.induction_on generalizing f with
    | empty => exact le_of_eq (congrArg k (Profile.ext fun a => eq a (by simp)))
    | @insert t s _ ih =>
      have um : MeasurableSet (U t) :=
        (u t).measurableSet
      let g := f ⊔ f'.restrict um
      have gg : g ≤ f' := sup_le le (fun a => by by_cases hz : a ∈ U t <;> simp [hz])
      refine le_trans (small f g le_sup_left (gg.trans le') ⟨t,?_⟩) (ih g gg ?_)
      · intro a ha
        change a ∈ {b : TimeGroup G | |b.1.toAdd - t| ≤ δ}
        refine closure_minimal ?_
          (isClosed_le ((continuous_fst.toAdd.sub continuous_const).abs) continuous_const) ha
        intro b hb
        suffices b ∈ U t by exact le_of_lt (show |b.1.toAdd - t| < δ from this)
        by_contra hn
        exact hb (by simp [g, hn])
      · intro a ha
        by_cases ht : a ∈ U t
        · simp [g, ht, le a]
        · have e := eq a (by simpa using And.intro ht ha)
          simp [g, ht, e]
  obtain ⟨s,hs⟩ := f'.hasCompactSupport.elim_finite_subcover U u
    (fun a _ => mem_iUnion.mpr ⟨a.1.toAdd, by simpa [U]⟩)
  refine chain s f f' le le' fun a ha => ?_
  refine (le a).eq_of_not_lt fun hlt => ?_
  have := hs (subset_closure ((f.nonneg a).trans_lt hlt).ne')
  obtain ⟨t,ht,hat⟩ := mem_iUnion₂.mp this
  exact ha t ht hat

end OT

omit [T2Space G] [SecondCountableTopology G] in
theorem sumWave_sub {f f' : Profile G} (le : f ≤ f') (g : Profile G)
    (i : Integrable (pairing f g) μ) (i' : Integrable (pairing f' g) μ) :
    sumWave μ (f'-f) g = sumWave μ f' g - sumWave μ f g := by
  unfold sumWave
  rw [pairing_sub le]
  exact integral_sub i' i

private theorem shorter (fin : FiniteOffOne μ) (sep : Disjoint (tsupport F) (tsupport J))
    (price : Bounds c μ F J) (hit : Here c x F J)
    {δ : ℝ} (δpos : 0 < δ) {f f' g : Profile G}
    (hf : f ≤ f') (hf' : f' ≤ F) (hg : g ≤ J)
    (t : ℝ) (short : ∀ a ∈ tsupport ((f'-f : Profile G).toFun), |a.1.toAdd - t| ≤ δ) :
    c f' g - c f g ≤
      sumWave (μ.restrict {z | |z.1.toAdd - x| ≤ 3*δ}) (f'-f) g := by
  let s := {b : TimeGroup G | |b.1.toAdd - (t+x)| < 2*δ}
  have os : IsOpen s := isOpen_lt (by fun_prop) continuous_const
  let k := g.restrict os.measurableSet
  have kg : k ≤ g := fun b => by by_cases h : b ∈ s <;> simp [k, h]
  have cut : c f' g - c f g ≤ c f' k - c f k := by
    by_contra! h
    obtain ⟨a,ha,b,hb,eq⟩ := hit hf hf' kg hg h
    have bs : b ∈ s := by
      change _ < 2*δ
      rw [eq, add_sub_add_right_eq_sub]
      exact (short a ha).trans_lt (by linarith)
    obtain ⟨b',bs',ne⟩ := mem_closure_iff.mp hb s os bs
    exact ne (by simp [k, bs'])
  refine (cut.trans (price hf hf' (kg.trans hg))).trans ?_
  have i (h : Profile G) (le : h ≤ J) : Integrable (pairing (f'-f) h) μ :=
    integrable_pairing _ _ fin (sep.mono
      (profile_support_mono (tsub_le_self.trans hf')) (profile_support_mono le))
  unfold sumWave
  have meas : MeasurableSet {z : TimeGroup G | |z.1.toAdd - x| ≤ 3*δ} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [← integral_indicator meas]
  apply integral_mono (i k (kg.trans hg)) ((i g hg).indicator meas)
  intro z
  by_cases nz : pairing (f'-f) k z = 0
  · exact nz.le.trans (indicator_nonneg (fun _ _ => pairing_nonneg ..) _)
  rw [indicator_of_mem]
  · exact pairing_mono le_rfl kg z
  obtain ⟨a,ha,hb⟩ := pairing_test _ _ _ nz
  have b : a*z ∈ s := by
    by_contra n
    exact hb (by simp [k, n])
  have s₁ := abs_le.mp (short a (subset_closure ha))
  have s₂ := abs_lt.mp (show |a.1.toAdd + z.1.toAdd - (t+x)| < 2*δ from b)
  change |z.1.toAdd - x| ≤ 3*δ
  exact abs_le.mpr (by constructor <;> linarith)

theorem shortfall_mono (fin : FiniteOffOne μ) (sep : Disjoint (tsupport F) (tsupport J))
    (price : Bounds c μ F J) (hit : Here c x F J)
    {f f' g : Profile G} (le : f ≤ f') (hf : f' ≤ F) (hg : g ≤ J) :
    sumWave (μ.restrict (stamp x)) f g - c f g ≤
      sumWave (μ.restrict (stamp x)) f' g - c f' g := by
  obtain ⟨d,anti,pos,tend⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let E (n : ℕ) := {z : TimeGroup G | |z.1.toAdd - x| ≤ 3 * d n}
  have eq : stamp x = ⋂ n, E n := by
    ext z
    rw [mem_iInter]
    constructor
    · rintro (h : z.1.toAdd = x) n
      change _ ≤ 3 * d n
      rw [h, sub_self, abs_zero]
      linarith [pos n]
    · intro h
      have := ge_of_tendsto' (tend.const_mul 3)
        (show ∀ n, |z.1.toAdd - x| ≤ 3 * d n from h)
      simpa [stamp, sub_eq_zero] using this
  have i (f) (h : f ≤ F) : Integrable (pairing f g) μ :=
    integrable_pairing _ _ fin (sep.mono (profile_support_mono h) (profile_support_mono hg))
  have lim (f) (h : f ≤ F) :
      Tendsto (fun n => sumWave (μ.restrict (E n)) f g) atTop
        (𝓝 (sumWave (μ.restrict (stamp x)) f g)) := by
    rw [eq]
    apply tendsto_setIntegral_of_antitone
    · exact fun _ => (isClosed_le (by fun_prop) continuous_const).measurableSet
    · intro m n mn z h
      change _ ≤ 3 * d n at h
      exact h.trans (mul_le_mul_of_nonneg_left (anti.antitone mn) (by norm_num))
    · exact ⟨0,(i f h).integrableOn⟩
  apply le_of_tendsto_of_tendsto' ((lim f (le.trans hf)).sub_const _) ((lim f' hf).sub_const _)
  intro n
  refine slicing (fun f => sumWave (μ.restrict (E n)) f g - c f g) (pos n) ?_ le hf
  rintro a b ab bF ⟨t,short⟩
  have h : c b g - c a g ≤ sumWave (μ.restrict (E n)) (b-a) g :=
    shorter fin sep price hit (pos n) ab bF hg t short
  rw [sumWave_sub ab g (i a (ab.trans bF)).restrict (i b bF).restrict] at h
  linarith

omit [T2Space G] [SecondCountableTopology G] in
theorem sumWave_stamp_swap (inv : MeasurePreserving (·⁻¹) μ μ) (x : ℝ) (f g : Profile G) :
    sumWave (μ.restrict (stamp (-x))) g f = sumWave (μ.restrict (stamp x)) f g := by
  unfold sumWave
  have mr : MeasurableSet (stamp (G := G) (-x)) :=
    (isClosed_eq continuous_fst.toAdd continuous_const).measurableSet
  have eq : (·⁻¹) ⁻¹' stamp (G := G) (-x) = stamp x := by ext; simp [stamp]
  rw [← (inv.restrict_preimage mr).integral_comp ?_, eq]
  · simp [pairing_swap]
  · exact (Homeomorph.inv _).measurableEmbedding

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] in
theorem Here.swap (h : Here c x F J) (sym : ∀ f g, c f g = c g f) :
    Here c (-x) J F := by
  intro g g' f f' g₁ g₂ f₁ f₂ hlt
  rw [sym g', sym g, sym g' f', sym g f'] at hlt
  obtain ⟨a,ha,b,hb,e⟩ := h f₁ f₂ g₁ g₂ (by linarith)
  exact ⟨b,hb,a,ha,by rw [e]; ring⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
