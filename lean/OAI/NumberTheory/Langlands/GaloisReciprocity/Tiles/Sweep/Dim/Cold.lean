module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.API
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# The shallow lower bound

A static cold test prevents a weak center.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep

open ArithmeticGeometry.Langlands
open Logic.Langlands.Pulse

variable [Scope] [Clock] {K : Type}

theorem Dim.cold {L : ∀ [Tick], Mill} {T : ∀ [Tick], ℝ} {N : ℕ} [NeZero N]
    {a : ∀ [Tick], Pack.Pad K} {d : ∀ [Tick], Deck L a}
    {b : ∀ [Tick], Fin N → Band}
    (dim : Dim T b d)
    (w : Often L.Works)
    {t : ∀ [Tick], L.S.Flag d.A} (m : Mild t)
    {C : ℝ} (p : dot t t ≤ uf.std C)
    (v : ∀ u : ∀ [Tick], Band, Docked (2*T) u →
      1 ≤ dot (d.x u 0) ((L.slot .low u).play t)) :
    N ≤ 4 * C := by
  obtain ⟨place,r,z,h,e⟩ := dim
  have g := (m.play (works_rank w)).tame
  have hit : 1 ≤ dot z (L.F.board.play t) := by
    have s := h.test (.refl _) _ g (m.free_board w _ _)
    simp only [Rack.run_refl] at s
    refine le_trans (le_ink_avg ?_) s
    intro i
    simp only [Rack.run_refl, Beam.flag_play]
    exact v _ ((place i.1.1.1).row (i.1.1.2,i.1.2))

  have q := pow_le_pow_left₀ zero_le_one
    (hit.trans ((le_abs_self _).trans (dot_abs h.tame g))) 2
  rw [one_pow, mul_pow, h.tame.power, g.power, dot_play (works_rank w)] at q
  have hr := q.trans (mul_le_mul e p (power_nn t) ((power_nn z).trans e))
  have std : Often ((N:ℝ) ≤ 4*C) := by
    pulse [hr] with hit
    rw [div_mul_eq_mul_div] at hit
    have : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
    exact (one_le_div this).mp hit
  exact std.exists_tick.choose_spec

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep
