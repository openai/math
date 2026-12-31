module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Score

/-!
# Comparing columns one and three with the middle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

namespace Pawn

open _root_.CategoryTheory DG PIT Supply Emission Wall Teller Lab

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ}
  {P : Pawn x U F m p}

open Collapse

variable [AngleLaw] (h : P.Fits b n)
  {mode : Seal.Mode} {wage : ((x.scene U F m).sec mode).C.Obj → ℂ} {exact : Prop}
  {g : MvPolynomial (Option F) ℂ} {k : ℝ} {i : ℕ}

-- Composite VP type equalities
set_option backward.isDefEq.lazyProjDelta false

open Keel

abbrev Fits.hinge (h : P.Fits b n) (i : ℕ) : ℚ≥0 := ⟨P.ε i,h.nonneg i⟩
abbrev Fits.wave (h : P.Fits b n) (i) := h.fan h.fea i

namespace Card

variable (c : P.Card i mode wage (F.light n) exact g k)

variable [ChimeLaw]

include c

private theorem hop_pulses (j : ℕ) (t : P.scene.seed.Obj) :
    Pulses ((h.till i).mark (h.hinge i • c.tip)) ((h.wave i).map (hop t j)) := by
  apply (ChimeLaw.get (h.fits i) (h.fea i)).pulse
  change P.ρ i (stepFee (P.ε i) j t.2) - P.ρ i (stepFee (P.ε i) (j+1) t.2) = _
  rw [← map_sub, stepFee_step]
  change P.ε i • P.v i = h.hinge i • c.tip.val
  rw [c.val]
  rfl

theorem pass (t : P.scene.seed.Obj) (no : ¬exact) (small : h.hinge i ≤ 1) :
    Pass (c.inkmark h 1) ((h.wave i).map (hop t 2)) := by
  unfold inkmark
  rw [c.plus no]
  exact plus_side (E := (P.Q i).E) (d := c.tip) (r := h.hinge i) (q := 1)
    (h.drawer i).law (c.hop_pulses h 2 t) small

theorem drop (t : P.scene.seed.Obj) (yes : exact) {r} (small : h.hinge i ≤ r) :
    Drop (c.inkmark h r) ((h.wave i).map (hop t 1)) := by
  apply minus_side (E := (P.Q i).E) (d := c.tip) (e := c.sign)
    (r := h.hinge i) (q := r) (h.drawer i).law (c.hop_pulses h 1 t) small
  obtain ⟨N,e,u⟩ := c.minus yes
  have w : (P.D i).q.W ≤ ((h.hinge i * N : ℚ≥0) : ℝ) * (P.D i).price.depth := by
    rw [NNRat.cast_mul]
    exact u
  have pos : 0 < h.hinge i * N := by
    by_contra! hh
    rw [nonpos_iff_eq_zero.mp hh, NNRat.cast_zero, zero_mul] at w
    exact (h.fits i).ready.window.not_ge w
  rw [e, ← mul_smul]
  exact (ChimeLaw.get (h.fits i) (h.fea i)).dark _ pos w _

private theorem line (no : ¬exact)
    {z y : ℚ} (u : z ≤ y) (r : ℚ≥0) (e : (r : ℚ) = y-z) (t) :
    Pulses (c.inkmark h r) ((h.wave i).map (.vertical (G := yard) (H := P.scene.seed) 2
      (show P.scene.seed.edge (t,y) (t,z) from .vertical t ⟨sub_nonneg.mpr u⟩))) := by
  apply (ChimeLaw.get (h.fits i) (h.fea i)).pulse
  change P.ρ i y - P.ρ i z = (r • c.sign).val
  rw [← map_sub, c.plus no, ← e]
  change (r : ℚ) • P.v i = r • c.tip.val
  rw [c.val]
  rfl

def due (c : P.Card i mode wage (F.light n) exact g k)
    (t : P.scene.seed.Obj) :=
  debt (h.till i).home (Venue.promote (P.path i) (Venue.symbol g)) (c.pay h)
    ((h.wave i).obj (2,t))

private theorem compare (no : ¬exact) {z y : ℚ} (u : z ≤ y) (t) :
    c.due h (t,y) = c.due h (t,z) :=
  (c.line h no u ⟨y-z,sub_nonneg.mpr u⟩ rfl t).debt_eq (c.self h _) (c.ink h _)
    (debt_isCharge _ (Venue.staffed (h.drawer i).bench) (c.charge h))

theorem steady (no : ¬exact) {t z : P.scene.seed.Obj} (e : t.1 = z.1) :
    c.due h t = c.due h z := by
  obtain ⟨t,a⟩ := t
  obtain ⟨z,d⟩ := z
  obtain rfl : t = z := e
  rcases le_total d a with u|u
  · exact c.compare h no u t
  · exact (c.compare h no u t).symm

end Card
end Pawn

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
