module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire.WireMarker
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire.WireBasic
public import OAI.LinearAlgebra.Langlands.MatrixTape.Norm

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire.Valid

open LinearAlgebra.Langlands.MatrixTape

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S}
  {L : Type} [NormedField L] {σ : L →+* QpBar ℓ} {w : d.Wire L}
  {m : Modulation S}

/-- Galois transition incidence implies physical row-column crossing. -/
lemma dot_of_incidence (h : w.Valid σ) {g g' k : S}
    (hkg : k*g = g') (hp : m.plus g = m.plus g')
    (hi : d.Incidence g g' (fun i => ι ((d.V i).char k))) :
    (w.marker m g).hot ⬝ᵥ (w.marker m g').cold = 0 := by
  simp only [marker, row_dotProduct_col, hp]
  apply h.pair
  have ht (i) : Matrix.trace (w.rho g⁻¹ i * w.rho g' i) = Matrix.trace (w.rho k i) := by
    rw [Matrix.trace_mul_comm, ← Pi.mul_apply, ← map_mul, ← hkg, mul_inv_cancel_right]
  simp only [ht, ← h.char]
  exact hi

lemma dot_self (h : w.Valid σ) (hd : d.Basic) (m : Modulation S) (g : S) :
    (w.marker m g).hot ⬝ᵥ (w.marker m g).cold = 0 := by
  simp only [marker, row_dotProduct_col, ← Pi.mul_apply, ← map_mul,
    inv_mul_cancel, map_one, Pi.one_apply, Matrix.trace_one, Fintype.card_fin]
  exact h.pair_self hd _ _

private lemma chord_dot (h : w.Valid σ) (hd : d.Basic) (hm : m.Basic)
    {c : S} (hc : Chord c) (g : S) :
    (w.marker m g).hot ⬝ᵥ (w.marker m (c*g)).cold = 0 := by
  refine h.dot_of_incidence (k := c) rfl ?_ ?_
  · rw [Modulation.plus, Modulation.plus, hm.chord_invar hc g]
  · unfold ProbeData.Incidence
    rw [(hd.chord_invar hc).1 g, (hd.chord_invar hc).2 g]
    exact hd.chord hc g

lemma chord (h : w.Valid σ) (hd : d.Basic) (hm : m.Basic)
    {c : S} (hc : Chord c) (g : S) :
    (w.marker m g).Cross (w.marker m (c*g)) := by
  refine ⟨chord_dot h hd hm hc g, ?_⟩
  have hci : Chord c⁻¹ := by
    obtain ⟨τ, ht⟩ := hc
    exact ⟨τ, ht.symm⟩
  simpa using chord_dot h hd hm hci (c*g)

lemma continuous_cold (h : w.Valid σ) (hd : d.Basic) (hm : m.Basic) :
    Continuous (fun g => (w.marker m g).cold) := by
  apply continuous_col _ h.continuous
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [hm.lc.eventually_eq g, (h.lc_α hd (m.plus g)).eventually_eq g]
    with g' hb ha
  have hp : m.plus g' = m.plus g := by rw [Modulation.plus, Modulation.plus, hb]
  simpa only [hp] using ha

lemma continuous_hot (h : w.Valid σ) (hd : d.Basic) (hm : m.Basic) :
    Continuous (fun g => (w.marker m g).hot) := by
  apply continuous_row _ (h.continuous.comp continuous_inv)
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [hm.lc.eventually_eq g, (h.lc_β hd (m.plus g)).eventually_eq g]
    with g' hb ha
  have hp : m.plus g' = m.plus g := by rw [Modulation.plus, Modulation.plus, hb]
  simpa only [hp] using ha

/-- Valid physical markers. -/
theorem marker_valid {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
    {τ : F →+* QpBar ℓ} {v : d.Wire F}
    (h : v.Valid τ) (hd : d.Basic) (m : Modulation S) (g : S) :
    (v.marker m g).Valid where
  dot := h.dot_self hd m g
  cold_unit := (h.integral.norm_col hd.size_pos _ _).trans (h.norm_α hd _ _)
  hot_unit := (h.integral.norm_row hd.size_pos _ _).trans (h.norm_β hd _ _)

lemma rho_eq_one (h : w.Valid σ) {k : S} (hk : ∀ i, (d.V i).ρ k = 1) :
    w.rho k = 1 := by
  apply blocksMap_injective σ σ.injective
  rw [map_one]
  funext i
  obtain ⟨e, he⟩ := h.basis i
  rw [← he, hk, LinearMap.toMatrix_one, Pi.one_apply]

lemma marker_invar (h : w.Valid σ) {k : S}
    (hk : ∀ i, (d.V i).ρ k = 1)
    (hd : d.Invar k) (hm : m.Invar k) (g) :
    w.marker m (k*g) = w.marker m g := by
  have hk' : w.rho k⁻¹ = 1 := by
    have := congrArg w.rho (inv_mul_cancel k)
    rwa [map_one, map_mul, h.rho_eq_one hk, mul_one] at this
  have hp : m.plus (k*g) = m.plus g := by rw [Modulation.plus, Modulation.plus, hm g]
  simp only [marker, map_mul, h.rho_eq_one hk, mul_inv_rev, hk', one_mul, mul_one,
    hp, h.α_eq _ (hd.1 g) (hd.2 g), h.β_eq _ (hd.1 g) (hd.2 g)]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire.Valid
