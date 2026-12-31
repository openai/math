module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire.WireMarker
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Color

/-!
# The cold and hot physical words in the coordinates for wiring

Compatibility simultaneously in the complex and physical worlds. Includes
descendability to each width.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {D : Hub}
    {X : Print K d D} {P : d.I ⊕ d.J → Param (galMask K S)} {w : d.Wire D.K}
    {m : Modulation S}

namespace Sound

open ArithmeticGeometry.Langlands

variable (h : X.Sound P w m)
include h

lemma plus_desc {g g' : S} (hg : (X.C.F 0).proj g = (X.C.F 0).proj g') :
    m.plus g = m.plus g' := by
  rw [Modulation.plus, Modulation.plus, (h.desc hg).2.2]

lemma cold_token (g₀ : S) (r) : ∃ a : D.R,
    D.active a = d.coldCoeff (m.plus g₀) g₀ r ∧
    ∀ (g : S), (X.C.F 0).proj g = (X.C.F 0).proj g₀ → ∀ k i j,
      ((w.marker m g).sig k).cold ⟨r, i, j⟩ =
        D.red k a * (X.τ r).V k ((X.C.F k).proj g) i j := by
  obtain ⟨a, ha, e⟩ := h.cold (m.plus g₀) g₀ r
  refine ⟨a, e, ?_⟩
  intro g hg k i j
  have ha' : Word.Red (w.α (m.plus g) g r) (D.red k a) := by
    rw [h.plus_desc hg, (h.wire_desc hg _).1]
    exact ⟨_, ha, rfl⟩
  exact (ha'.mul (h.red r k g i j)).eq

lemma hot_token (g₀ : S) (r) : ∃ a : D.R,
    D.active a = d.hotCoeff (m.plus g₀) g₀ r ∧
    ∀ (g : S), (X.C.F 0).proj g = (X.C.F 0).proj g₀ → ∀ k i j,
      ((w.marker m g).sig k).hot ⟨r, i, j⟩ =
        D.red k a * (X.τ r).V k ((X.C.F k).proj g)⁻¹ j i := by
  obtain ⟨a, ha, e⟩ := h.hot (m.plus g₀) g₀ r
  refine ⟨a, e, ?_⟩
  intro g hg k i j
  have ha' : Word.Red (w.β (m.plus g) g r) (D.red k a) := by
    rw [h.plus_desc hg, (h.wire_desc hg _).2]
    exact ⟨_, ha, rfl⟩
  rw [← map_inv]
  exact (ha'.mul (h.red r k g⁻¹ j i)).eq

lemma sig_desc {k} {g g' : S} (hg : (X.C.F k).proj g = (X.C.F k).proj g') :
    (w.marker m g).sig k = (w.marker m g').sig k := by
  have e := h.proj_zero hg
  ext ⟨r, i, j⟩
  · obtain ⟨a, _, f⟩ := h.cold_token g' r
    rw [f g e, f g' rfl, hg]
  · obtain ⟨a, _, f⟩ := h.hot_token g' r
    rw [f g e, f g' rfl, hg]

end Sound

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print
