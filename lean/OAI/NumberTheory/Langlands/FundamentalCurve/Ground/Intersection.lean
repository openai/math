module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.RawGeometry
import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Duration
import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.OrbitWitness
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Sequence

/-! Proof of the geometry-only intersection rules used for
`fc:topos:intersection`. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open Filter Topology

variable {G : Ground} {a : Pattern G.Z} {x y : G.Z} {c : Pattern G.Pt}

private theorem val (hc : G.Restriction x y a c) (χ : G.Pt) :
    c χ = (G.D a x y χ).toReal := by
  rw [← hc.height, ENNReal.toReal_ofReal (c.nonneg χ)]

variable [G.Places] [G.OrbitRules]

private theorem eventually_out {F : ℕ → Pattern G.Z} (h : a.Tightens F) {χ}
    (hx : χ ∉ G.incidence x y a.carrier) :
    ∀ᶠ n in atTop, χ ∉ G.incidence x y (F n).carrier := by
  rw [mem_incidence_iff] at hx
  have k := (closed_placements x y χ).isOpen_compl.mem_nhdsSet.mpr
    (show a.carrier ⊆ _ from fun z hz e => hx ⟨z, hz, e⟩)
  filter_upwards [h.eventually_carrier k] with n kn
  rw [mem_incidence_iff]
  rintro ⟨_, hz, e⟩
  exact kn hz e

variable [G.LambdaRules] [G.Vague] [G.Shrinking]

private def restrict (out : x / y ∉ a.carrier) : Pattern G.Pt where
  carrier := G.incidence x y a.carrier
  height χ := (G.D a x y χ).toReal
  isCompact := by
    rw [← incidence_shift]
    exact compact_incidence (a.shift x y).isCompact (by simpa)
  nonneg _ := ENNReal.toReal_nonneg
  upper := upper_toReal_D out
  support_subset χ h := by
    by_contra hx
    exact h (show (G.D a x y χ).toReal = 0 by rw [D_out hx]; rfl)

private theorem cofinal (out : x / y ∉ a.carrier) (hc : G.Restriction x y a c)
    {U} (hu : c.Envelope U) :
    ∃ F, a.Envelope F ∧ x / y ∉ F.carrier ∧
        ∀ χ ∈ G.incidence x y F.carrier,
          G.D F x y χ < ENNReal.ofReal (U χ) := by
  obtain ⟨F, h, k⟩ : ∃ F, a.Tightens F ∧ ∀ n, x / y ∉ (F n).carrier := by
    obtain ⟨F, h⟩ := a.exists_tightens
    obtain ⟨m, k⟩ := eventually_atTop.mp (h.eventually_notMem out)
    exact ⟨_, h.subseq
      (show StrictMono (fun n => n + m) from fun _ _ e => Nat.add_lt_add_right e _),
      fun _ => k _ (Nat.le_add_left ..)⟩
  let : T2Space G.Pt := OrbitRules.t2
  have anti : Antitone (fun n => restrict (k n)) := by
    intro i j e
    exact ⟨incidence_mono _ _ (h.antitone e).1,
      fun χ => ENNReal.toReal_mono (D_finite _ (k i) χ) (D_mono (h.antitone e).2 _ _ _)⟩
  suffices ∃ n, (restrict (k n)).Margin U by
    obtain ⟨n, hn⟩ := this
    exact ⟨_, h.envelope n, k n, fun χ hx =>
      (ENNReal.lt_ofReal_iff_toReal_lt (D_finite _ (k n) χ)).mpr (hn χ hx)⟩
  apply Pattern.exists_margin anti hu.cutoff.continuous
  intro χ
  by_cases hx : χ ∈ c.carrier
  · have lim : Tendsto (fun n => restrict (k n) χ) atTop (𝓝 (c χ)) := by
      rw [val hc]
      exact (ENNReal.continuousAt_toReal (D_finite _ out χ)).tendsto.comp (tendsto_D out h χ)
    obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds (hu.margin χ hx))).exists
    exact ⟨n, fun _ => hn⟩
  · rw [hc.carrier] at hx
    obtain ⟨n, hn⟩ := (eventually_out h hx).exists
    exact ⟨n, fun h => (hn h).elim⟩

variable (G)

theorem intersectionRules [G.Separated] : G.IntersectionRules where
  finite := D_finite _
  zero := D_out
  lower x y _ := lower_D x y
  restrict out := ⟨restrict out, rfl,
    fun χ => ENNReal.ofReal_toReal (D_finite _ out χ)⟩
  continuous out hc h := by
    rw [funext (val hc)]
    exact continuous_iff_continuousAt.mpr fun χ =>
      (ENNReal.continuousAt_toReal (D_finite _ out χ)).comp (continuous_D out h).continuousAt
  margin := D_margin
  cofinal a b c := cofinal a b c
  orbit := orbit_witness G

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
