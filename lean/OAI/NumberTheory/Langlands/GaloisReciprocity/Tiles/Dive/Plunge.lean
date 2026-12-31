module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Vessel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WindowOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Temperature
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Meter
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hearth

/-!
# Shallow dive
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
open ArithmeticGeometry.Langlands.Pack Logic.Langlands.Pulse Real

variable {M : Mission}

lemma base_log (a : Pad ℝ) [NeZero a.radix] (m n : ℕ) [NeZero n] :
    log (Nat.card (Base a m n)) = a.size + m*log n := by
  change log (Nat.card (Veil.Word a × (Fin m → ZMod n))) = _
  rw [Nat.card_prod,Nat.cast_mul,
    log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne'),
    Veil.word_log,Nat.card_fun,Nat.card_fin, Nat.card_eq_fintype_card,
    ZMod.card,Nat.cast_pow,log_pow]

section
variable [Scope] [Clock]
    {T : ∀ [Tick], ℝ} {a : ∀ [Tick], Pad ℝ} [∀ [Tick], NeZero a.radix]
    {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ} {n : ∀ [Tick], ℕ} [∀ [Tick], NeZero n]
    (l : Lodge T a L P n)

include l

lemma Lodge.base_price {r : ℝ} (d : Often (a.digits = 1 ∧ a.depth ≤ r*a.size)) :
    Often (log (Nat.card (Base a M.r n)) + 2*a.depth ≤ purse M r * a.size) := by
  pulse [d,l.grid,l.valid] with f g v
  rw [base_log,purse]
  have one : 1 ≤ a.depth := by
    linarith [v.depth,v.margin,digit_le v,Veil.half_g v]
  calc
    _ ≤ a.size + M.r*(2*(r*a.size)) + 2*(r*a.size) := by
      gcongr
      · linarith [g.2,f.2]
      · exact f.2
    _ = _ := by ring

lemma Lodge.mesh (w : Asphalt L P)
    {Core : ∀ [Tick], Alphabet} (p : ∀ [Tick], Port (Base a M.r n) Core) :
    Sweep.Steers T realBase (M.value M.d) (vessel L p) := by
  apply l.steers p
  · intro b hb
    exact w.handy_paint hb.toWindow _ (fun _ =>
      mild_tag l.world.climate _ (hides_price l.valid))
  · intro b hb θ _
    exact (w.handy_paint hb.toWindow _ (fun _ =>
      mild_tag l.world.climate _ (ask_price l.valid))).cheap

end

theorem probe [Sweep.Helm] : ProbeDecks M := by
  intro _ _ T a _ L P n _ r l w _ d
  obtain ⟨e,g⟩ := Sweep.Helm.pilot (l.mesh w (.refl _))
  exact ⟨_,e,g (l.base_price d)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
