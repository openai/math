module

import OAI.NumberTheory.Langlands.Score.ScoreBounds
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pressure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FlagGhost

/-!
# Euler equality and support for steam

In particular, comparing two engines with the same cost penalty.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open Logic.Langlands.Pulse

abbrev Recipe.score {L : Mill} {A : Alphabet} (r : Recipe L A) (z : L.F.board.Flag A) :=
  r.board (.refl A) z

variable [Scope] [Clock] {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}
  {r r' : ∀ [Tick], Recipe L A} {z z' : ∀ [Tick], L.F.board.Flag A}
  {p p' : ∀ [Tick], ℝ}

namespace Steam

lemma pay_real (h : Steam r z) (hw : Often L.Works) :
    ∃ p : ∀ [Tick], ℝ, Often ((L.F.cost r.side).pay z = ↑p) := by
  obtain ⟨c,-,g⟩ := h.fee
  refine ⟨((L.F.cost r.side).pay z).toReal, ?_⟩
  pulse [g,hw] with g w
  have n := (L.F.cost r.side).pay_nonneg (w.sound.cost_total _) z
  exact (EReal.coe_toReal (g.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe (0:ℝ)).trans_le n).ne').symm

private lemma slack' (h : Steam r z) (t : Tame z')
    (f : Often (z'.InRange (-(2*cap)) (2*cap)))
    (hp : Often ((L.F.cost r.side).pay z = ↑p)) (hq : Often ((L.F.cost r.side).pay z' = ↑p')) :
    ink (r.score z') - dot z z' - ink (2*cap / r.mass * p') ≤
      ink (r.score z) - dot z z - ink (2*cap / r.mass * p) := by
  have a := h.slack (.refl A) z' t f (p'-p) (by
    pulse [hp,hq] with hp hq
    rw [hp,hq,← EReal.coe_add,add_sub_cancel])
  simp only [Rack.run_refl, mul_sub, ink_sub] at a
  unfold Recipe.score
  linarith

lemma euler (h : Steam r z) (hp : Often ((L.F.cost r.side).pay z = ↑p)) :
    ink (r.score z) - dot z z - ink (2*cap / r.mass * p) = 0 := by
  let x := ink (r.score z) - dot z z - ink (2*cap / r.mass * p)
  have g (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 2) : uf.std c * x ≤ x := by
    have t : Tame (z.scale c) := h.tame.scale (by pulse; exact hc) (limited_std c).moderate
    have e := h.slack' (p':=c*p) t (by
      pulse [show Often (z.InRange (-cap) cap) from h.fits] with u
      have : c*cap ≤ 2*cap := by gcongr; linarith [cap_ge]
      exact (u.scale hc).mono (by linarith) this) hp (by
        pulse [hp] with u
        rw [Fee.pay_scale _ _ hc,u,EReal.coe_mul])
    have pay : glim (2*cap / r.mass * (c*p)) = glim (c*(2*cap / r.mass * p)) := by
      pulse; ring
    have score : glim (r.score (z.scale c)) = glim (c*r.score z) := by
      pulse
      simp only [Recipe.score,Recipe.board,Beam.flag_scale]
      simp only [← Score2.dilate_eq,
        pairing_dilate_right _ _ hc,Finset.mul_expect]
    rw [ink_congr score,ink_congr pay,ink_std_mul,ink_std_mul,dot_comm,dot_scale_std _ _ hc,
      ← mul_sub,← mul_sub] at e
    exact e
  change x = 0
  have a := g 0 le_rfl (by norm_num)
  have b := g 2 (by norm_num) le_rfl
  simp at a b
  rw [show uf.std (2:ℝ) = 2 by pulse; rfl] at b
  linarith

lemma varies (h : Steam r z) (g : Steam r' z')
    (hw : Often L.Works) (m : Often (r.mass = r'.mass))
    (s : Often (r.side = r'.side)) :
    dot z z - dot z' z' + gap2 z z' ≤
      2 * ink (r.score z - r'.score z) := by
  obtain ⟨p,hp⟩ := h.pay_real hw
  obtain ⟨p',hq⟩ := g.pay_real hw
  have v := g.slack' h.tame (by
    pulse [show Often (z.InRange (-cap) cap) from h.fits] with u
    exact u.mono (by linarith [cap_ge]) (by linarith [cap_ge])) hq (p':=p) (by
      pulse [hp,s] with a b; rwa [← b])
  have eq : glim (2*cap / r'.mass * p) = glim (2*cap / r.mass * p) := by
    pulse [m] with m; rw [m]
  rw [dot_comm,ink_congr eq,g.euler hq] at v
  rw [gap2_eq,ink_sub]
  linarith only [v,h.euler hp]

end Steam
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
