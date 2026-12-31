module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.ProfileRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Guard

/-!
# Geometry of the splitting construction

The profile choices in `fc:gates:splitting`, before doing any
operator theory.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open Set Filter TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K]
variable {a b c F H : Pattern (TimeGroup K)} {U V : ℕ → Pattern (TimeGroup K)}

theorem Triangle.ne_zero (h : Triangle a b c) (ha : a ≠ 0) (hb : b ≠ 0) : c ≠ 0 := by
  obtain ⟨x, hx⟩ := carrier_nonempty.mpr ha
  obtain ⟨y, hy⟩ := carrier_nonempty.mpr hb
  exact carrier_nonempty.mp ⟨_, (h _ hx _ hy).1⟩

variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K]

theorem Guard.eventually (h : Guard a b c) (hc : Continuous c.height)
    (ha : a.Tightens U) (hb : b.Tightens V) :
    ∀ᶠ n in atTop, Guard (U n) (V n) c := by
  let s : Set ((TimeGroup K × ℝ) × (TimeGroup K × ℝ)) :=
    {z | z.1.2 + z.2.2 / scale z.1.1 < c (z.1.1 * z.2.1)}
  have hs : IsOpen s :=
    isOpen_lt (continuous_fst.snd.add (continuous_snd.snd.div
      (continuous_scale.comp continuous_fst.fst) (fun _ => scale_ne_zero _)))
      (hc.comp (continuous_fst.fst.mul continuous_snd.fst))
  have k : a.hypo ×ˢ b.hypo ⊆ s :=
    fun _ hz => (add_le_add hz.1.2.2
      (div_le_div_of_nonneg_right hz.2.2.2 (scale_pos _).le)).trans_lt (h _ hz.1.1 _ hz.2.1)
  filter_upwards [ha.eventually_prod hb (hs.mem_nhdsSet.mpr k)] with n kn
  intro x hx y hy
  exact kn (show ((x, U n x), (y, V n y)) ∈ _ from ⟨mem_hypo hx, mem_hypo hy⟩)

variable [SecondCountableTopology K]

theorem Guard.eventually_left (h : Guard a b c) (hc : Continuous c.height)
    (ha : a.Tightens U) : ∀ᶠ n in atTop, Guard (U n) b c := by
  obtain ⟨V, hb⟩ := b.exists_tightens
  exact (h.eventually hc ha hb).mono fun n k =>
    k.mono le_rfl (hb.envelope n).le le_rfl

variable [CylRules K]

/-- Choose the two main profiles and the auxiliary profile for the
splitting. We assume the triangle directly for the inner profile
(as follows from the hypotheses in `fc:gates:splitting`). -/
theorem exists_profiles_split (h : Triangle a b F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hH : F.Envelope H) :
    ∃ A B M u v : Pattern (TimeGroup K),
      A.IsProfile ∧ B.IsProfile ∧ M.IsProfile ∧ u.IsProfile ∧ v.IsProfile ∧
      A ≠ 0 ∧ B ≠ 0 ∧ M ≠ 0 ∧
      a.Envelope u ∧ b.Envelope v ∧
      Guard A F B ∧ Guard A.flip B H ∧ Guard A u M ∧ Guard M v B := by
  obtain ⟨B, pB, eB, eH⟩ := hH.profile_between
  obtain ⟨m, tm, pm⟩ := a.exists_tightens_profile
  obtain ⟨v, tv, pv⟩ := b.exists_tightens_profile
  obtain ⟨i, hi⟩ := ((h.guard eB.margin).eventually pB.cutoff.continuous tm tv).exists
  obtain ⟨A, tA, pA⟩ := exists_tightens_profile (single (1 : TimeGroup K) 0)
  have tA' := tA.flip
  rw [flip_id] at tA'
  obtain ⟨n, h₀, h₁, h₂⟩ := ((eB.margin.guard_left.eventually_left
    pB.cutoff.continuous tA).and ((eH.margin.guard_left.eventually_left
      hH.cutoff.continuous tA').and
      ((tm.step i).guard_left.eventually_left (pm i).cutoff.continuous tA))).exists
  exact ⟨A n, B, m i, m (i + 1), v i, pA _, pB, pm _, pm _, pv _,
    (tA.envelope n).ne_zero (single_ne_zero _ _), eB.ne_zero (h.ne_zero ha hb),
    (tm.envelope i).ne_zero ha, tm.envelope _, tv.envelope _, h₀, h₁, h₂, hi⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
