module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Lighting
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.FrameAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Slant
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Deep
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Colors
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Tools
import OAI.NumberTheory.Langlands.GaloisReciprocity.Defect
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WindowOps

/-! # Assembling the literal estimates -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

open ArithmeticGeometry.Langlands

open Logic.Langlands.Pulse

lemma pays [Scope] [Clock] (L : ∀ [Tick], Mill) : Recipe.BoardPays L := by
  unfold Recipe.BoardPays
  pulse
  intro s A x y hx hy
  exact Fee.pay_add_le _ hx hy

variable [Tile.ExposureAPI] [EN.PredictionResults] [EN.InformationBoundResults]
  [Lamps]

lemma outcomes [Scope] [Clock] {M : Mission} {d : ℕ} {k C D E P₀ : ℝ} {l : ℕ}
    {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}
    {S : ∀ [Tick], Sheet M} {B : ∀ [Tick], Pack.Box ℝ} {prec : ∀ [Tick], ℝ}
    {V A : ∀ [Tick], Alphabet} {a : ∀ [Tick], Setup S V A}
    (e : Paper k L P B prec S) (t : Tune prec a)
    (tests : ∀ c f, Tile.RawTests M.r c f E) (plate : Plate M d P₀ C D l)
    (hk : 0 ≤ k) (ck : 2*C ≤ k) (ek : 4*E ≤ k) :
    Outcomes d k L P B prec a := by
  have g := t.good e
  exact {
    good := g
    asphalt w _ hb := paved_band d w g hb
    asphalt_probe w _ hb := paved_probe d w g hb
    raw _ := contrast_probe d e.world g tests ek hk
    prize hb u := (targets_probe d e.world hb u).1
    power hb u := (targets_probe d e.world hb u).2
    cheap_probe hb _ small cheap := restore_probe d e.world g hb
      (contrast_probe d e.world g tests ek hk _) small cheap
      (Lamps.add e.world.works (e.world.bench hb _))
    edged := e.edged t
    probed := e.probed t
    recorded := e.recorded t
    billed := e.billed t
    framed := by
      intro bot eng b hb rows z hz gap _ hη
      obtain ⟨lo, hi⟩ := glows_pair e.world g hb eng rows
      obtain ⟨p, q⟩ := calibrated e hb hz gap t plate ck hη bot
      exact ⟨⟨lo.toRuns, p⟩, ⟨hi.toRuns, q⟩⟩ }

open Real

public theorem proved [Tile.FrameAPI] [Tile.RawAPI] : LiteralAPI := by
  constructor
  intro M d
  obtain ⟨H, hH, choose⟩ := Tile.ExposureAPI.choose M.r
  obtain ⟨P₀, C, D, l, plate⟩ := exists_plate M d
  obtain ⟨E, hE, tests⟩ := Tile.RawAPI.tests M.r
  obtain ⟨k, hk, hHk, hCk, hEk⟩ :
      ∃ k : ℝ, 2 ≤ k ∧ 2*H+2 ≤ k ∧ 2*C ≤ k ∧ 4*E ≤ k := by
    refine ⟨2 + 2*H + 2*C + 4*E, ?_, ?_, ?_, ?_⟩ <;> linarith [plate.pos]
  refine ⟨k, hk, ?_, ?_, ?_, ?_⟩
  · intro B box prec depth
    obtain ⟨c, f, s⟩ := Tile.ExposureAPI.bits box.pos.le depth
    obtain ⟨t, h⟩ := choose box s
    refine ⟨⟨c, f, t⟩, box, ⟨?_, ?_⟩, ?_, depth, H, hH.le, hHk, h⟩
    · exact (Real.le_log_iff_exp_le (Digit.N_pos _)).mpr s.coarse
    · exact (Real.log_le_iff_le_exp (Digit.N_pos _)).mpr s.coarse'
    · rw [Sheet.cast_n, Real.le_log_iff_exp_le (Digit.N_pos _), Real.log_le_iff_le_exp (Digit.N_pos _)]
      exact ⟨s.full, s.full'⟩

  · intro _ _ L P B prec S p V A a t
    exact outcomes p t tests plate (by linarith) hCk hEk
  · intro _ _ L P B prec S p
    exact deep tests p
  · intro _ _ L P B prec S p w V amp t
    exact slant d (pays L.toMill) p w t

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
