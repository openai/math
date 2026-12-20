module

public import OAI.NumberTheory.ShaFiniteness.Arch.DescentStep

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

open OAI.NumberTheory.RankCircuits EC NSA Jets OAI.NumberTheory.HeckeWeil.AR Param

variable [FlagTheory.{1}]
  {u : Param} {E : Geo} {D : ActData E u} {S : Square D.script}
  {t : Tape S} [t.Valid] {m : Meter (F t.Cut)}
  {J : ArchKit D.arena} {s : ℝ} {W : Workshop D s} {M : Type} {l : Layout u M}

variable {Y Y₀ X z : F t.Cut}

private lemma dist_args_le (hz : (blocks t W).Fits z) (hX : (blocks t W).Fits X) :
    dist ((blocks t W).add z (full u)) ((blocks t W).add X (half u))
      ≤ dist z X + r0 := by
  rw [hz.add_eq_cadd, hX.add_eq_cadd]
  refine (dist_cadd_le ..).trans (add_le_add le_rfl (t.dist_offset_le (by money only [u]) ?_))
  generalize W.coarseProbe = b
  standardize
  intro x
  simp only [half, full, Pi.smul_apply, smul_eq_mul, abs_le]
  constructor <;> linarith [tilt_large (b x), tilt_nonpos (b x)]

private lemma start_obj (a : Start t m W Y Y₀) (b : Comparator t J W l Y X) :
    objective t (fund u s) X Y₀ ≤ 5 * mist u ^ 2 := by
  have hd : dist Y₀ X ≤ mist u + mist u :=
    (dist_triangle_right ..).trans (add_le_add a.close b.close)
  unfold objective
  have hs : spread t.ht Y₀ / fund u s ≤ mist u ^ 2 := by
    rw [div_le_iff₀ (fund_pos u W.pos), mul_comm]
    exact a.spread_le
  exact (add_le_add (pow_le_pow_left₀ dist_nonneg hd 2) hs).trans_eq (by ring)

private lemma movement_sq (ch : StepCharge t J W l) (hm : t.Calibrated m)
    (b : Comparator t J W l Y X)
    (c : Clean t m W.port l.mark.bits z)
    (hmin : ∀ y, Candidate t m W.port y →
      objective t (fund u s) X z ≤ objective t (fund u s) X y + tol u)
    (i : Fin u.cap) (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) :
    movement t J W l i β z (full u) ^ 2 ≤
      4 * (tol u * (dist z X + r0 + tol u/2) + 2 * tol u) := by
  have hz := c.fits
  have hX := b.symm.fits (W := W)
  have e := Blocks.step_energy (blocks t W) (full u) (T t J W l i β) (isometry_T t J W l i β)
    hz hX (1/2) (b.motion i β hβ)
  let y := step t J W l i β z
  let R := (blocks t W).flag (full u)
  have he : dist y X ^ 2 + 2 * (1 - 1/2) * (pair y R - pair z R) +
      movement t J W l i β z (full u) ^ 2 / 4 ≤
      dist z X ^ 2 + tol u * (dist z X + r0 + tol u/2) :=
    e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (dist_args_le hz hX) le_rfl) (by money only)))
  have hc : spread t.ht y / fund u s ≤
      spread t.ht z / fund u s + (pair y R - pair z R + tol u) := by
    refine (div_le_div_of_nonneg_right
      (ch i β z ⟨c.simple, c.toCandidate.small hm⟩ c.cap hz)
      (fund_pos u W.pos).le).trans ?_
    rw [add_div, mul_div_cancel_left₀ _ (fund_pos u W.pos).ne']
  specialize hmin y (c.toCandidate.after_step J l i β)
  unfold objective at hmin
  linarith only [he, hc, hmin]

private lemma movement_transfer {N : ℕ} [NeZero N]
    (c : Clean t m W.port l.mark.bits z)
    (i : Fin u.cap) (β : M → ℤ) :
    let H := cadd z (W.offset t N)
    dist (T t J W l i β H) H ≤ movement t J W l i β z (full u) +
      2 * (r0 / N + r0 / rows u) := by
  intro H
  let H' := (blocks t W).add z (full u)
  refine (dist_triangle4 _ (T t J W l i β H') H' H).trans ?_
  rw [(isometry_T t J W l i β).dist_eq, dist_comm H' H]
  have hd : dist H H' ≤ r0 / N + r0 / rows u := by
    unfold H H'
    rw [c.fits.add_eq_cadd]
    refine (dist_cadd_le ..).trans ?_
    rw [dist_self, zero_add]
    exact W.dist_offset ..
  rw [add_comm (dist H H'), add_assoc, ← two_mul]
  exact add_le_add le_rfl (by gcongr)

theorem descent (ch : StepCharge t J W l) (hm : t.Calibrated m)
    (seed : Seed t m J W l Y)
    (a : Start t m W Y Y₀) (b : Comparator t J W l Y X)
    {N : ℕ} [NeZero N] (hN : u.P ^ (100 * A) ≤ N) :
    ∃ z, Prepared t m J W l N Y z := by
  have hc := fund_pos u W.pos
  obtain ⟨z,c,hmin⟩ := a.candidate.near_min hm
    ((pool_small _ _ _ D.large W.pos).prod (u.k_sized D.large W.pos).small)
    D.room b.symm l.disj hc (show 0 < tol u by money)
  have hz := (hmin _ a.candidate).trans (add_le_add (start_obj a b) le_rfl)
  have hd : dist z X ≤ fog u / 2 := by
    have hh := div_nonneg (Tape.spread_nonneg (c.toCandidate.small hm)) hc.le
    have := (le_add_of_nonneg_right hh).trans hz
    money only [this]
  refine ⟨z, seed,c.avoids,c.fresh,c.simple,c.cap,?_,?_,?_⟩
  · exact (dist_triangle _ X _).trans ((add_le_add hd b.close).trans (by money))
  · change _ ≤ fund u s
    have he : spread t.ht z / fund u s ≤ 1 :=
      ((le_add_of_nonneg_left (sq_nonneg _)).trans hz).trans (by money)
    exact (div_le_one hc).mp he
  · intro i β hβ H
    refine (movement_transfer (N := N) c i β).trans ?_
    have hd' : 0 ≤ dist z X := dist_nonneg
    have hmv : movement t J W l i β z (full u) ≤ 1 / u.P ^ (9*A) := by
      money only [movement_sq ch hm b c hmin i β hβ, hd, hd']
    money only [hmv,hN]

end OAI.NumberTheory.ShaFiniteness.Arch
