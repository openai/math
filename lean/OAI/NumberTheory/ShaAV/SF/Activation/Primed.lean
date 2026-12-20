module

public import OAI.NumberTheory.ShaAV.SF.Activation.Primer
import OAI.NumberTheory.ShaAV.SF.Activation.Mount
import OAI.NumberTheory.ShaAV.SF.Activation.Endgame
import OAI.NumberTheory.ShaFiniteness.Activation.Rental

/- Modified from ShaFiniteness.Activation.Primed; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC ParamV OAI.NumberTheory.HeckeWeil.AR Jets

variable [TapeTheory] [FlagTheory.{1}]

namespace Activation.SceneV

variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

private lemma transported_unwarp {x} {X : c.Flag} (h : c.S.Exposes c.slot x X)
    {b : d.script.Bop} (hb : ∀ σ, Eligible d.n c.l.safe (b σ)) :
    c.S.Transport c.slot (fun σ => unwarp (c.S.tape.act (b σ)) x) (unwarp (c.P.act b) X) :=
  h.unwarped (fun σ => (hb σ).rat) (fun σ => (hb σ).act _)
    (c.full.eligible_bijective hb)

private lemma sum_rare {f : d.script.Br → ℝ} {I : Finset d.script.Br}
    (hI : (1 - 1 / u.X) * (Nat.card d.script.Br : ℝ) ≤ I.card)
    (lo : ∀ σ ∈ I, f σ ≤ (Arch.fogV u + 1 / u.P ^ (8*A)) ^ 2)
    (hi : ∀ σ, f σ ≤ 16) :
    c.slot.val.width / d.script.g * ∑ σ, f σ ≤ scale c.q / u.L ^ (0.1:ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card, d.script.card_br] at hI
  have e : (I.card : ℝ) + (Iᶜ.card : ℝ) = d.script.g := by
    rw [← Nat.cast_add, Finset.card_add_card_compl, d.script.card_br]
  have h : (I.card : ℝ) ≤ d.script.g := e ▸ le_add_of_nonneg_right (by positivity)
  have k : (Iᶜ.card : ℝ) ≤ 1 / u.X * d.script.g := by linarith
  rw [← Finset.sum_add_sum_compl I]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (Finset.sum_le_sum lo) (Finset.sum_le_sum (fun σ _ => hi σ)))
    (div_nonneg c.slot.val.width_pos.le d.script.g_pos.le)).trans ?_
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  change (actSlot c.q).width / _ * _ ≤ _
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right h (sq_nonneg _))
      (mul_le_mul_of_nonneg_right k (by norm_num : (0:ℝ) ≤ 16)))
    (div_nonneg (actSlot c.q).width_pos.le d.script.g_pos.le)).trans ?_
  rw [mul_comm (1 / u.X) _, mul_assoc d.script.g, ← mul_add, ← mul_assoc,
    div_mul_cancel₀ _ d.script.g_pos.ne', actSlot_width]
  money only

variable {c} {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
    {y z : F c.S.tape.Cut}

private lemma ends
    (p : Arch.SeedV c.S.tape c.S.raw J w c.l y) (hm : c.S.tape.Calibrated c.S.raw)
    (Y : c.Flag) (h : c.S.Exposes c.slot (clip y (-C0) C0) Y) :
    c.AtEnds w J Y := by
  intro s b G I hI hb k
  rw [(transported_unwarp c h hb).dist_sq_eq (c.transported_route h G)]
  refine sum_rare c hI (fun σ hσ => ?_) (fun σ => ?_)
  · rcases k σ hσ with ⟨_,a,e⟩ | ⟨eb,f,e⟩
    · exact pow_le_pow_left₀ dist_nonneg (p.endpoint hm a e) _
    · rw [eb, e, p.endpoint_dummy hm, dist_self, zero_pow (by decide)]
      exact sq_nonneg _
  · rw [warp_clip, unwarp_clip, show (16:ℝ) = (2+2)^2 by norm_num]
    refine pow_le_pow_left₀ dist_nonneg ((dist_clip_le ..).trans ((dist_triangle _ 0 _).trans ?_)) _
    rw [dist_comm 0, ← size, ← size, size_unwarp, size_warp]
    exact add_le_add p.size_Y p.size_Y

private lemma paths {N : ℕ} [NeZero N] (fine : u.P ^ (100*A) ≤ N)
    (p : Arch.PreparedV c.S.tape c.S.raw J w c.l N y z)
    (X : c.Flag) (h : c.S.Exposes c.slot p.padOffset X) :
    c.AtPaths w J X := by
  intro s b b' k
  have hb (σ) : Eligible d.n c.l.safe (b σ) := by
    obtain ⟨f,h₀,_,a,_⟩ := (k σ).via
    rw [← h₀]
    exact (a 0).1
  rw [(transported_unwarp c h hb).gap_eq
    (transported_unwarp c h fun σ => (k σ).finalEligible)]
  exact (c.slot_sum_le (fun σ => p.path fine (k σ))).trans (by money)

end Activation.SceneV

open Activation.SceneV

/-- Slot primer theorem from archimedean preparation. -/
instance primerTheoryV [PriceTheory] [ArchTheoryV] : PrimerTheoryV where
  primer c w J N _ fine T low := by
    have cal := c.S.calibrated T.tensor
    obtain ⟨_,_,p⟩ := ArchTheoryV.prepare c.S.tape c.S.raw J w c.l N cal fine
    exact mount p T low (ends p.toSeedV cal) (paths fine p)

end OAI.NumberTheory.ShaFiniteness
