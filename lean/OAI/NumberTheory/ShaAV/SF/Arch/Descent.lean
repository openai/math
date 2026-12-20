module

public import OAI.NumberTheory.ShaAV.SF.Arch.DescentStep

/- Modified from ShaFiniteness.Arch.Descent; see also credits in ShaFiniteness. -/

/-!
# High-degree descent

The height loss is paid by distance decrease, so minimize a single
combined objective. We minimize over finite recipe flags that have
many spare ports but no restriction on using the actual marker and
workshop port; a symmetry allows taking a near-minimizer clean of
both. The half-offset taper comparator supplies the metric control
in this descent; the starting seed supplies the initial height bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA Jets OAI.NumberTheory.HeckeWeil.AR ParamV

variable [FlagTheory.{1}]
  {u : ParamV} {D : ActDataV u} {S : Square D.script}
  {t : Tape S} [t.Valid] {m : Meter (F t.Cut)}
  {J : ArchKitV D.arena} {s : ℝ} {W : WorkshopV D s} {M : Type} {l : LayoutV u M}

variable {Y Y₀ X z : F t.Cut}

private lemma dist_args_leV (hz : (blocksV t W).Fits z) (hX : (blocksV t W).Fits X) :
    dist ((blocksV t W).add z (fullV u)) ((blocksV t W).add X (halfV u))
      ≤ dist z X + r0 := by
  rw [hz.add_eq_cadd, hX.add_eq_cadd]
  refine (dist_cadd_le ..).trans (add_le_add le_rfl (t.dist_offset_le (by money only [u]) ?_))
  generalize W.coarseProbe = b
  standardize
  intro x
  simp only [halfV, fullV, Pi.smul_apply, smul_eq_mul, abs_le]
  constructor <;> linarith [tilt_large (b x), tilt_nonpos (b x)]

private lemma start_objV (a : StartV t m W Y Y₀) (b : ComparatorV t J W l Y X) :
    objective t (fundV u s) X Y₀ ≤ 5 * mistV u ^ 2 := by
  have hd : dist Y₀ X ≤ mistV u + mistV u :=
    (dist_triangle_right ..).trans (add_le_add a.close b.close)
  unfold objective
  have hs : spread t.ht Y₀ / fundV u s ≤ mistV u ^ 2 := by
    rw [div_le_iff₀ (fund_posV u W.pos), mul_comm]
    exact a.spread_le
  exact (add_le_add (pow_le_pow_left₀ dist_nonneg hd 2) hs).trans_eq (by ring)

private lemma movement_sqV (ch : StepChargeV t J W l) (hm : t.Calibrated m)
    (b : ComparatorV t J W l Y X)
    (c : Clean t m W.port l.mark.bits z)
    (hmin : ∀ y, Candidate t m W.port y →
      objective t (fundV u s) X z ≤ objective t (fundV u s) X y + tolV u)
    (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim) (hβ : ∀ x, |β x| ≤ u.r) :
    movementV t J W l i β axis z (fullV u) ^ 2 ≤
      4 * (tolV u * (dist z X + r0 + tolV u/2) + 2 * tolV u) := by
  have hz := c.fitsV
  have hX := b.symm.fitsV (W := W)
  have e := Blocks.step_energy (blocksV t W) (fullV u) (TV t J W l i β axis) (isometry_TV t J W l i β axis)
    hz hX (1/2) (b.motion i β axis hβ)
  let y := stepV t J W l i β axis z
  let R := (blocksV t W).flag (fullV u)
  have he : dist y X ^ 2 + 2 * (1 - 1/2) * (pair y R - pair z R) +
      movementV t J W l i β axis z (fullV u) ^ 2 / 4 ≤
      dist z X ^ 2 + tolV u * (dist z X + r0 + tolV u/2) :=
    e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (dist_args_leV hz hX) le_rfl) (by money only)))
  have hc : spread t.ht y / fundV u s ≤
      spread t.ht z / fundV u s + (pair y R - pair z R + tolV u) := by
    refine (div_le_div_of_nonneg_right
      (ch i β axis z ⟨c.simple, c.toCandidate.small hm⟩ c.cap hz)
      (fund_posV u W.pos).le).trans ?_
    rw [add_div, mul_div_cancel_left₀ _ (fund_posV u W.pos).ne']
  specialize hmin y (c.toCandidate.after_stepV J l i β axis)
  unfold objective at hmin
  linarith only [he, hc, hmin]

private lemma movement_transferV {N : ℕ} [NeZero N]
    (c : Clean t m W.port l.mark.bits z)
    (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim) :
    let H := cadd z (W.offset t N)
    dist (TV t J W l i β axis H) H ≤ movementV t J W l i β axis z (fullV u) +
      2 * (r0 / N + r0 / rowsV u) := by
  intro H
  let H' := (blocksV t W).add z (fullV u)
  refine (dist_triangle4 _ (TV t J W l i β axis H') H' H).trans ?_
  rw [(isometry_TV t J W l i β axis).dist_eq, dist_comm H' H]
  have hd : dist H H' ≤ r0 / N + r0 / rowsV u := by
    unfold H H'
    rw [c.fitsV.add_eq_cadd]
    refine (dist_cadd_le ..).trans ?_
    rw [dist_self, zero_add]
    exact W.dist_offset ..
  rw [add_comm (dist H H'), add_assoc, ← two_mul]
  exact add_le_add le_rfl (by gcongr)

theorem descentV (ch : StepChargeV t J W l) (hm : t.Calibrated m)
    (seed : SeedV t m J W l Y)
    (a : StartV t m W Y Y₀) (b : ComparatorV t J W l Y X)
    {N : ℕ} [NeZero N] (hN : u.P ^ (100 * A) ≤ N) :
    ∃ z, PreparedV t m J W l N Y z := by
  have hc := fund_posV u W.pos
  obtain ⟨z,c,hmin⟩ := a.candidate.near_min hm
    ((pool_smallV _ _ _ D.large W.pos).prod (u.k_sized D.large W.pos).small)
    D.room b.symm l.disj hc (show 0 < tolV u by money)
  have hz := (hmin _ a.candidate).trans (add_le_add (start_objV a b) le_rfl)
  have hd : dist z X ≤ fogV u / 2 := by
    have hh := div_nonneg (Tape.spread_nonneg (c.toCandidate.small hm)) hc.le
    have := (le_add_of_nonneg_right hh).trans hz
    money (budget := 500000) only [this]
  refine ⟨z, seed,c.avoids,c.fresh,c.simple,c.cap,?_,?_,?_⟩
  · exact (dist_triangle _ X _).trans ((add_le_add hd b.close).trans (by money))
  · change _ ≤ fundV u s
    have he : spread t.ht z / fundV u s ≤ 1 :=
      ((le_add_of_nonneg_left (sq_nonneg _)).trans hz).trans (by money)
    exact (div_le_one hc).mp he
  · intro i β hβ axis H
    refine (movement_transferV (N := N) c i β axis).trans ?_
    have hd' : 0 ≤ dist z X := dist_nonneg
    have hmv : movementV t J W l i β axis z (fullV u) ≤ 1 / u.P ^ (9*A) := by
      money (budget := 500000) only [movement_sqV ch hm b c hmin i β axis hβ, hd, hd']
    money only [hmv,hN]

end OAI.NumberTheory.ShaFiniteness.Arch
