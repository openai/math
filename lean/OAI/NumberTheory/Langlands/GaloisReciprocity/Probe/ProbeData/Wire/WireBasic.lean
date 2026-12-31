module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.WaveCoeff
public import OAI.LinearAlgebra.Langlands.MatrixTape.Base

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire

open LinearAlgebra.Langlands.MatrixTape

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {L : Type}

section

variable [Semiring L]

@[ext] lemma ext {w w' : d.Wire L} (hr : w.rho = w'.rho)
    (hc : w.α = w'.α) (hh : w.β = w'.β) : w = w' := by
  cases w; cases w'; simp_all

end

variable [NormedField L] {σ : L →+* QpBar ℓ} {w : d.Wire L}

namespace Valid

lemma char (h : w.Valid σ) (i) (g : S) :
    (d.V i).char g = σ (w.rho g i).trace := by
  obtain ⟨e, he⟩ := h.basis i
  rw [FRep.char, LinearMap.trace_eq_matrix_trace _ e, he, blocksMap_apply]
  simp [Matrix.trace]

lemma norm_α (h : w.Valid σ) (hd : d.Basic) (p : Bool) (g : S) :
    ‖w.α p g‖ = 1 := by
  rw [← norm_pi_map h.isometry]
  simpa only [← h.col, RingEquiv.symm_apply_apply] using hd.coldCoeff_unit p g

lemma norm_β (h : w.Valid σ) (hd : d.Basic) (p : Bool) (g : S) :
    ‖w.β p g‖ = 1 := by
  rw [← norm_pi_map h.isometry]
  simpa only [← h.row, RingEquiv.symm_apply_apply] using hd.hotCoeff_unit p g

lemma α_eq (h : w.Valid σ) (p : Bool) {g g' : S}
    (hx : d.x g = d.x g') (hy : d.y g = d.y g') : w.α p g = w.α p g' := by
  funext i
  apply σ.injective
  apply ι.injective
  rw [h.col, h.col, coldCoeff_eq p hx hy]

lemma β_eq (h : w.Valid σ) (p : Bool) {g g' : S}
    (hx : d.x g = d.x g') (hy : d.y g = d.y g') : w.β p g = w.β p g' := by
  funext i
  apply σ.injective
  apply ι.injective
  rw [h.row, h.row, hotCoeff_eq p hx hy]

lemma lc_α (h : w.Valid σ) (hd : d.Basic) (p : Bool) : IsLocallyConstant (w.α p) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [hd.lc_x.eventually_eq g, hd.lc_y.eventually_eq g] with _ hx hy
  exact h.α_eq p hx hy

lemma lc_β (h : w.Valid σ) (hd : d.Basic) (p : Bool) : IsLocallyConstant (w.β p) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [hd.lc_x.eventually_eq g, hd.lc_y.eventually_eq g] with _ hx hy
  exact h.β_eq p hx hy

lemma pair (h : w.Valid σ) (p : Bool) {g g' : S} {t : d.I ⊕ d.J → L}
    (ht : d.Incidence g g' (fun i => ι (σ (t i)))) :
    ∑ i, w.β p g i * w.α p g' i * t i = 0 := by
  apply σ.injective
  apply ι.injective
  simp only [map_sum, map_mul, h.row, h.col, map_zero]
  exact ht.coeff p

lemma pair_self (h : w.Valid σ) (hd : d.Basic) (p : Bool) (g : S) :
    ∑ i, w.β p g i * w.α p g i * (d.size i : L) = 0 := by
  apply h.pair
  simp only [map_natCast]
  exact hd.incidence_self g

lemma of_map (h : (w.map σ).Valid (RingHom.id _)) (hσ : Isometry σ) : w.Valid σ where
  isometry := hσ
  integral := (integral_map_iff hσ _).mp h.integral
  continuous := (continuous_blocksMap_iff hσ).mp h.continuous
  basis i := by
    obtain ⟨e, he⟩ := h.basis i
    exact ⟨e, fun g => he g⟩
  col p g i := h.col p g i
  row p g i := h.row p g i

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire.Valid
