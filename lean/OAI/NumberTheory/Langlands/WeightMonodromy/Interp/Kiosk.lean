module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Drive.Fare
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps

/-! Paying the sweep tags. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open Analysis.Langlands

open GaloisReciprocity Tiles Logic.Langlands.Pulse Real
open Veil

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

variable [Scope] [Clock]
variable {X : Input p} {s : ∀ [Tick], Side} {b : ∀ [Tick], Band}
variable {K r : ℝ} {n : ℕ}

/-- Mesh paying argument as in `Tiles.Asphalt.handy`. -/
lemma Rated.mesh {m : ∀ [Tick], ℕ} {c : ∀ [Tick], Cartridge X m}
    (h : Rated K n c) (hb : Bench c.L s b)
    (g : Moderate rate (glim (fun [Tick] => (m:ℝ))))
    {A : ∀ [Tick], Alphabet}
    {x : ∀ [Tick], (c.pix s b).pane → c.L.S.Flag A}
    (f : Mild ((c.pix s b).paint c.L.F x)) :
    Handy ((c.pix s b).paint c.L.F x) := by
  refine ⟨f,f.tame,_,f.clip wide_cap,?_,?_⟩
  · unfold Fits; pulse; exact Score.inRange_clip _ (by linarith [cap_ge])
  refine Costs.of_ratio hb.volume (v :=
    2 * cap * (K*((m+1)/b.w)^n + 2) * b.vol s) ?_ ?_
  · rw [show glim (2*cap*(K*((m+1)/b.w)^n+2)*b.vol s / b.vol s) =
        glim (2*cap*(K*((m+1)*b.w⁻¹)^n+2)) by
      pulse [hb.volume] with v; rw [mul_div_cancel_right₀ _ v.ne',div_eq_mul_inv]]
    simp only [glim_mul,glim_cap,glim_add,glim_pow,glim_one]
    have a := (limited_std 2).moderate (s:=rate)
    exact (a.mul moderate_self).mul
      (((limited_std K).moderate.mul (((g.add moderate_one).mul hb.width).pow _)).add a)
  · pulse [h.slot,h.ok,hb.good] with l k g
    apply (Pixel.toll_clip_paint_le _ l (k.regular s g) (k.regPixel s g)
      (by linarith [cap_ge]) x).trans
    rw [EReal.coe_le_coe_iff]
    rw [mul_assoc _ _ (b.vol _),add_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add (k.energyPixel s g) ?_) (by linarith [cap_ge])
    rw [k.works.law.mass g,Band.vol,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (k.works.law.other g s) g.mp.le

namespace Loaded

variable {d : ∀ [Tick], Drive X} {c : ∀ [Tick], Cartridge X d.m}
variable (h : Loaded r K n d c)
include h

lemma budget : Often (temp d.a ^ 2 * log (Nat.card d.Board) ≤ X.budget r) := by
  pulse [h.depth_size] with g
  exact d.budget g

lemma size : Moderate base (glim (temp d.a ^ 2 * log (Nat.card d.Board))) := by
  apply (limited_std (X.budget r)).moderate.of_le
  · pulse
    exact mul_nonneg (sq_nonneg _) (log_nonneg (by exact_mod_cast Nat.card_pos))
  · pulse [h.budget] with g; exact g

lemma core : Moderate base (glim (temp d.a ^ 2 * log (Nat.card d.Core))) :=
  level_port h.size (.left ..)

lemma dial : Moderate base (glim (temp d.a ^ 2 * log (Nat.card (X.Dial d.m)))) :=
  level_port h.core (.left ..)

lemma send_low (hb : Bench c.L .low b) :
    Handy ((c.pix .low b).paint c.L.F
      (fun i => c.C.tag (d.port (c.line .low b i)) (-temp d.a))) := by
  have j := h.fixed hb (t := -temp d.a) (by simp only [neg_sq]; exact h.core) (.refl d.Core)
  have v := Handy.run (B := d.Core) (p := (.left ..)) (h.van hb
    (by pulse; exact temp_nonneg _) h.dial id (by pulse; exact .inl rfl))
  have s := h.fixed hb h.core d.parked
  refine (j.add (v.add s h.works hb) h.works hb).congr (hazy_of_eq ?_)
  pulse [h.slot,h.climate] with l g
  rw [← Pixel.paint_const (c.pix _ _) l, ← Pixel.paint_const (c.pix _ _) l,
    ← Pixel.paint_run _ l, ← Pixel.paint_add _ l, ← Pixel.paint_add _ l]
  congr 1
  funext i
  rw [d.cool g _ (temp_nonneg _),Climate.tag_trans]
  rfl

lemma hub (hb : Bench c.L .high b) :
    Handy ((c.pix .high b).paint c.L.F
      (fun i => c.C.tag (d.hub (c.line .high b i)) (temp d.a))) := by
  have v := Handy.run (B := d.Board) (p := (d.route.trans (.left ..))) (h.cab hb
    (by pulse; exact temp_nonneg _) h.dial id (by pulse; exact .inl rfl))
  refine (v.add (h.fixed hb h.size (.right ..)) h.works hb).congr (hazy_of_eq ?_)
  pulse [h.slot,h.climate] with l g
  rw [← Pixel.paint_const (c.pix _ _) l,← Pixel.paint_run _ l, ← Pixel.paint_add _ l]
  congr 1
  funext i
  rw [d.route_hub g _ (temp_nonneg _),Climate.tag_trans]
  rfl

variable [EN.PredictionResults] {t : ∀ [Tick], d.Test}

lemma duo (hb : Bench c.L .high b) (pmt : Often (d.a.permits t)) :
    Handy ((c.pix .high b).paint c.L.F
      (fun i => c.C.tag (d.duo t (c.line .high b i)) (temp d.a))) := by
  rcases h.price with m | f
  · refine h.mesh hb ?_ (h.mild_paint _ _ (level_port h.size (d.duo t 0)))
    apply ((m.mul (limited_std (log p)⁻¹).moderate).add moderate_one).of_le
    · pulse; positivity
    · pulse; rw [← div_eq_mul_inv]; exact d.m_le
  · apply (h.fixed hb h.size (d.duo t 0)).congr
    refine Hazy.trans (y := ((c.pix .high b).paint c.L.F
      (fun _ => c.C.tag (d.duo t 0) (temp d.a)))) (hazy_of_eq ?_) ?_
    · pulse [h.slot] with l
      exact (Pixel.paint_const _ l _).symm
    · apply Hazy.paint _ h.slot
      intro i
      apply Hazy.symm
      apply hazy_gap2.mpr
      apply ink_eq_zero.mpr
      apply ((limited_std 4).moderate.mul_negligible f).mono
      apply leO_of_abs_le
      pulse [h.climate,pmt] with g pmt
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (d.fare g pmt _).trans (le_abs_self _)

lemma send_high (hb : Bench c.L .high b) (pmt : Often (d.a.permits t)) :
    Handy ((c.pix .high b).paint c.L.F
      (fun i => high c.C (d.phase t (c.line .high b i)))) := by
  have j := h.fixed hb (t := -temp d.a) (by simp only [neg_sq]; exact h.size) (.refl d.Board)
  refine (((h.duo hb pmt).add (h.hub hb) h.works hb).add j h.works hb).congr (hazy_of_eq ?_)
  pulse [h.slot,h.climate] with l g
  rw [← Pixel.paint_const (c.pix _ _) l,← Pixel.paint_add _ l,← Pixel.paint_add _ l]
  congr 1
  funext i
  exact (d.warm g t _).symm

end Loaded
end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
