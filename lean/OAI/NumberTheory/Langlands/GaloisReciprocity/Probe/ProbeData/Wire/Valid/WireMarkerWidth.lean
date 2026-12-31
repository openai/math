module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire.WireMarker
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire.WireBasic
public import OAI.LinearAlgebra.Langlands.MatrixTape.Span

/-!
# Marker spans over an orbit
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire.Valid

open LinearAlgebra.Langlands

open MatrixTape

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S}
  {L : Type} [NormedField L] {σ : L →+* QpBar ℓ} {w : d.Wire L}
  {m : Modulation S} {T : Type*}

lemma spanDim_rho (h : w.Valid σ) (f : T → S) :
    spanDim L (fun t => w.rho (f t)) =
    spanDim (QpBar ℓ) (fun t i => (d.V i).ρ (f t)) := by
  choose e he using h.basis
  rw [← spanDim_blocksMap σ]
  let a := LinearEquiv.piCongrRight (fun i => LinearMap.toMatrix (e i) (e i))
  have ha (g) : blocksMap σ (w.rho g) = a (fun i => (d.V i).ρ g) :=
    (funext fun i => he i g).symm
  simp only [ha]
  exact spanDim_equiv a _

/-- If the tuple of all representation matrices lies in a space of dimension at most
`l` on a subgroup, the column/row spans on an orbit with invariant coefficients
are each at most `l`-dimensional. -/
lemma orbit_width (h : w.Valid σ) (f : T → S)
    (hd : ∀ t, d.Invar (f t)) (hm : ∀ t, m.Invar (f t))
    (hinv : ∀ t, ∃ t', f t' = (f t)⁻¹) {l : ℕ}
    (hf : spanDim (QpBar ℓ) (fun t i => (d.V i).ρ (f t)) ≤ l) (g : S) :
    spanDim L (fun t => (w.marker m (f t * g)).cold) ≤ l ∧
    spanDim L (fun t => (w.marker m (f t * g)).hot) ≤ l := by
  rw [← h.spanDim_rho] at hf
  have hp (t) : m.plus (f t * g) = m.plus g := by
    rw [Modulation.plus, Modulation.plus, hm t g]
  constructor
  · refine le_trans (spanDim_le_of_factor
      (colMap (w.α (m.plus g) g) ∘ₗ LinearMap.mulRight L (w.rho g)) ?_) hf
    intro t
    use t
    simp only [marker, hp, map_mul, h.α_eq _ ((hd t).1 g) ((hd t).2 g)]
    rfl
  · refine le_trans (spanDim_le_of_factor
      (rowMap (w.β (m.plus g) g) ∘ₗ LinearMap.mulLeft L (w.rho g⁻¹)) ?_) hf
    intro t
    obtain ⟨u, hu⟩ := hinv t
    use u
    simp only [marker, hp, hu, mul_inv_rev, map_mul, h.β_eq _ ((hd t).1 g) ((hd t).2 g)]
    rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire.Valid
