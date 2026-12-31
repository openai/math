module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Sound.Tokens
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Pack
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Tunes.Conduit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Glow
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.WaveCoeff

/-!
# Leads: hot row and cold column in the passive circuit
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {D : Hub}
    {X : Print K d D} {P : d.I ⊕ d.J → Param (galMask K S)} {w : d.Wire D.K}
    {m : Modulation S}

namespace Sound

open BlochKato.Cal _root_.Matrix _root_.Filter ProbeData

variable {hd : d.Basic}
    {I : Type} {U : UFrame I} {k : I → ℕ}
    {pick : ∀ i, ℂ → D.W (k i)} {L : LegList X.C k}
    {F : (X.pack hd).Channels U k}
    {g : I → S} {a : ∀ i, X.C.A (k i)} {z : TimeGroup X.C.base.G}

variable (h : X.Sound P w m)
    (hF : Tunes (X.pack hd) U k pick L F)
    (hl : L a z) (hg : ∀ᶠ i in U.f, (X.C.F (k i)).proj (g i) = a i ∧
      (X.C.F 0).proj (g i) = (X.C.F 0).proj (X.color z.2))
include h

private lemma pinU (r) (u) : ((X.pack hd).τ r).U u = X.prism u.2 r := by
  change (X.τ r).U u = _
  simp [Reel.Tint.U, Reel.Tint.rep, h.zero, prism]

private lemma pinU_inv (r) (u) : ((X.pack hd).τ r).U u⁻¹ = (X.prism u.2 r)ᴴ := by
  rw [h.pinU, prism]
  exact (h.tint r).T_inv _

include hF hl hg

theorem cold_lead : ∃ c : ℂ, c ≠ 0 ∧
    F ((X.pack hd).stamp .source 1) (X.stack hd)
      (fun i => replicateCol (Sq 1) ((w.marker m (g i)).sig (k i)).cold)
      (replicateCol (Sq 1) (c • X.column z.2 (m.plus (X.color z.2)))) := by
  refine ⟨_, hd.coldScalar_ne (m.plus (X.color z.2)) (X.color z.2), ?_⟩
  refine hF.sigma_col hl _ _ ?_
  intro r
  obtain ⟨b, e, hb⟩ := h.cold_token (X.color z.2) r
  refine ⟨b, ?_, ?_⟩
  · filter_upwards [hg] with i hi
    rw [← hi.1]
    exact hb (g i) hi.2 _
  · intro i j
    rw [h.pinU, e, coldCoeff]
    exact (mul_assoc _ _ _).symm

theorem hot_lead : ∃ (u : ∀ i, D.W (k i)) (c : ℂ), (∀ i, IsUnit (u i)) ∧ c ≠ 0 ∧
    F (X.stack hd) ((X.pack hd).stamp .target 1)
      (fun i => replicateRow (Sq 1) (u i • ((w.marker m (g i)).sig (k i)).hot))
      (replicateRow (Sq 1) (c • star (X.column z.2 (!(m.plus (X.color z.2)))))) := by
  refine ⟨fun i => (X.pack hd).wr () (a i), (X.pack hd).glow () z * d.hotScalar
      (m.plus (X.color z.2)) (X.color z.2),
    fun _ => Units.isUnit _, mul_ne_zero (by simp [Pattern.glow]) (hd.hotScalar_ne _ _), ?_⟩
  rw [mul_smul]
  refine hF.sigma_row hl _ _ ?_
  intro r
  obtain ⟨b, e, hb⟩ := h.hot_token (X.color z.2) r
  refine ⟨b, ?_, ?_⟩
  · filter_upwards [hg] with i hi
    rw [← hi.1]
    exact hb (g i) hi.2 _
  · intro i j
    rw [h.pinU_inv, e, hotCoeff, mul_assoc, conjTranspose_apply,
      Complex.star_def, ← map_mul]
    rfl

end Sound

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print
