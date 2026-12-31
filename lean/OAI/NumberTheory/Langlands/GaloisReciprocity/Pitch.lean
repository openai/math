module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Aperture
public import OAI.NumberTheory.Langlands.GaloisReciprocity.StageBudget

/-! Budgets for pitch pixels. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Analysis.Langlands ArithmeticIntersections

open Energy Set TimeGroup

/-- Total pixel budget if the address is determined by a cost-controlled label
and time relative to auxiliary cuts. -/
theorem Pixel.budget_of_meshBudget {K : Sky} (px : Pixel K) {α : Type*}
    {label : K.Z → α} {L C : ℝ} (h : MeshBudget K.energy label L C)
    (S : Scale) (hm : 1 ≤ S.M) (t : Finset ℝ) (ht : t.card ≤ Real.exp (S.M^250))
    (hpx : ∀ z w, label z = label w → Together t z.1.toAdd w.1.toAdd →
      px.tag z = px.tag w) {R : ℝ} (hR : C * (L + S.M^250 + 1) ≤ R) :
    px.Budget S R := by
  intro b hb s hs ι _ X hX hd
  have hlen : b.band.len ≤ 1 := b.band.len_le.trans (by norm_num [bandwidth])
  have e : b.band.lo + b.band.len = b.band.hi := add_sub_cancel ..
  have hpiece (i) :
      Energy.Piece label (t ∪ s) b.band.lo b.band.len b.age (X i).thick := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro z
      apply ((hX i).inside z).trans
      rw [Box.profile, Box.bar, Profile.coe_bar, indicator]
      split <;> simp [b.pos.le]
    · intro z hz
      rw [e]
      have hp := (lt_of_le_of_ne ((X i).thick.nonneg z) hz.symm).trans_le ((hX i).inside z)
      rw [Box.profile, Box.bar, Profile.coe_bar, indicator] at hp
      split at hp
      · rename_i hrect
        exact Ioc_subset_Icc_self hrect.1
      · exact (lt_irrefl _ hp).elim
    · intro z w hl hz hle hw hcut
      rw [e] at hw
      have htog : Together (t ∪ s) z.1.toAdd w.1.toAdd := by
        intro c hc
        exact ⟨fun h₁ ↦ (not_le.mp fun h₂ ↦ hcut c hc ⟨h₁, h₂⟩).le, le_trans hle⟩
      left
      exact (hX i).same ⟨hz, hle.trans hw.le⟩ ⟨hz.trans_le hle, hw.le⟩
        (hpx z w hl (htog.weaken Finset.subset_union_left))
        (htog.weaken Finset.subset_union_right)
  refine ⟨fun i ↦ ⟨h.jordan (hpiece i) hlen, h.finite (hpiece i) hlen⟩, ?_⟩
  have hmp : S.M ≤ S.M ^ 250 := le_self_pow₀ hm (by decide)
  refine (h.pay b.pos.le hpiece (fun i j hij z hz ↦ (hd hij z).resolve_left hz)
    hlen (n := S.M ^ 250 + 1) (by linarith) ?_ ?_).trans ?_
  · calc
      _ ≤ (t.card : ℝ) + s.card := by exact_mod_cast Finset.card_union_le t s
      _ ≤ _ := by
        rw [Real.exp_add]
        nlinarith only [ht, hs, Real.exp_pos (S.M^250), Real.add_one_le_exp 1]
  · exact (Real.exp_le_exp.mpr (by linarith : _ ≤ -S.M / 100)).trans hb
  calc
    _ ≤ R * Real.exp b.band.lo * b.age ^ 2 * b.band.len := by
      rw [← add_assoc]
      have := b.band.len_pos
      gcongr
    _ = _ := by unfold Box.mass FBand.lower; ring

open Filter FundamentalCurve LieQuotient

/-- Pitch-resolution pixels at a stage. -/
theorem pricePixel [HaveStageBudget] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    (q : LieQuotient T.K) :
    ∀ᶠ m : ℕ in atTop, ∀ (c : Backdrop T) (h : q ≤ c.q),
      ∃ px : Pixel c.sky,
        px.FiniteSpan ∧ px.Budget ⟨m⟩ ((m : ℝ) ^ 255) ∧
        ∀ z w, |z.1.toAdd| ≤ (m : ℝ) ^ 81 → px.tag z = px.tag w →
          TimeGroup.map (projOfLE h) (z⁻¹ * w) ∈ expBox (Real.exp (-((m : ℝ) ^ 111))) := by
  classical
  obtain ⟨C, hC⟩ := stageBudget q
  obtain ⟨D, hD, grid⟩ := (GeometryAPI.geometry q.G).gapGrid
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop D),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3 : ℝ))] with m hmC hmD hm
  set M := (m : ℝ)
  change C ≤ M at hmC
  change D ≤ M at hmD
  change 3 ≤ M at hm
  have hM : 1 ≤ M := by linarith
  have hMp : 0 < M := by linarith
  obtain ⟨g⟩ := grid (M ^ 111) (one_le_pow₀ hM) (M ^ 81)
  intro c h
  let π := TimeGroup.map (projOfLE h)
  let U := M ^ 81 + 1
  let tag (z : c.sky.Z) :=
    if -U < z.1.toAdd ∧ z.1.toAdd ≤ U then some (g.code (π z)) else none
  let : MeasurableSpace (Option (Fin g.n)) := ⊤
  have ht : Measurable tag :=
    Measurable.ite
      (measurableSet_Ioc.preimage (show Measurable (fun z : c.sky.Z ↦ z.1.toAdd) by fun_prop))
      ((Measurable.of_discrete (f := some)).comp (g.measurable.comp π.continuous.measurable))
      measurable_const
  let px : Pixel c.sky :=
    { Addr := Option (Fin g.n)
      tag := tag
      borel := fun i ↦ MeasurableSet.preimage (t := {i}) (by trivial) ht }
  refine ⟨px, ⟨U, none, ?_⟩, ?_, ?_⟩
  · intro z hz
    exact ite_eq_right fun hc ↦ not_le.mpr hz (abs_le.mpr ⟨hc.1.le, hc.2⟩)
  · apply px.budget_of_meshBudget ((hC.mesh c h).budget g.control) _ hM {-U, U}
    · calc
        _ ≤ (2 : ℝ) := by
          have hs := Finset.card_insert_le (-U) {U}
          rw [Finset.card_singleton] at hs
          exact_mod_cast hs
        _ ≤ Real.exp (M ^ 250) := by
          linarith [Real.add_one_le_exp (M ^ 250), one_le_pow₀ (n := 250) hM]
    · intro z w he hcut
      have eq : -U < z.1.toAdd ↔ -U < w.1.toAdd := by
        simpa using not_congr (hcut (-U) (by simp))
      change g.code (π z) = g.code (π w) at he
      change tag z = tag w
      simp only [tag, eq, he, hcut U (by simp)]
    · have hDp : 0 < D := by linarith
      have hb : D * M^111 ≤ M^250 := calc
        _ ≤ M * M^111 := by gcongr
        _ = M^112 := by rw [← pow_succ']
        _ ≤ _ := pow_le_pow_right₀ hM (by decide)
      calc
        C * (D * M^111 + M^250 + 1) ≤ M * (3 * M^250) := by
          gcongr
          linarith only [hb, one_le_pow₀ (n := 250) hM]
        _ ≤ M * (M * M^250) := by gcongr
        _ = M ^ 252 := by rw [← pow_succ', ← pow_succ']
        _ ≤ M ^ 255 := pow_le_pow_right₀ hM (by decide)
  · intro z w hz he
    have hz' : -U < z.1.toAdd ∧ z.1.toAdd ≤ U := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp hz
      unfold U
      constructor <;> linarith
    change tag z = tag w at he
    unfold tag at he
    rw [map_mul, map_inv]
    apply g.small hz
    rw [ite_eq_left hz'] at he
    split at he
    · exact Option.some.inj he
    contradiction

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
