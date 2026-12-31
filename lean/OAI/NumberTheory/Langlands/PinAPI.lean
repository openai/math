module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.BlochKato.TP.PinBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ambient

/-!
# Knob API

Canonical pins at Lie stages. Shadows, rank, functoriality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticIntersections Arith FundamentalCurve Tower Filter
open scoped Ac

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}

/-- Laws of the pin operation. -/
structure Knob (q : LieQuotient T.K) (l : t.Label q.G) (w : ℝ) : Prop where
  clear {p : Pin} : 0 ≤ p → p.Fits q → (t.T w).Clear (kPin q l w p)
  dark {p : Pin} : 0 ≤ p → p.Fits q → PinDark q l w p (kPin q l w p)
  detect {p : Pin} : 0 ≤ p → p.Fits q → ∀ {X}, (t.T w).Clear X → PinDark q l w p X →
    X ≤ kPin q l w p
  rank {p : Pin} : 0 ≤ p → p.Fits q →
    rk (kPin q l w p) = t.mult * max (w - Pin.width p) 0
  zero : kPin q l w 0 = ⊤
  sup {p e : Pin} : 0 ≤ p → p.Fits q → 0 ≤ e → e.Fits q →
    kPin q l w (p ⊔ e) = kPin q l w p ⊓ kPin q l w e

  post {q' : LieQuotient T.K} (le : q' ≤ q) {p : Pin} : 0 ≤ p → p.Fits q' →
    kPin q' (l.post (LieQuotient.projOfLE le)) w p = kPin q l w p
  kernel {r' : ℝ} {s : Tape B.P r'} {m : s.Label q.G} (hm : (Level.lie q).IsTape m)
    {w' : ℝ} (hw' : 0 ≤ w') (g : Mor (t.T w).obj (s.T w').obj)
    (h : ∀ᶠ f in Profile.thin q.G, ((t.T w).map (s.T w') g).push (l.kernel w f) ≤ m.kernel w' f)
    {p : Pin} (hp : 0 ≤ p) (fit : p.Fits q) :
    ((t.T w).map (s.T w') g).push (kPin q l w p) ≤ kPin q m w' p
  slots {r' : ℝ} {s : Tape B.P r'} {m : s.Label q.G} (hm : (Level.lie q).IsTape m)
    {w' : ℝ} (hw' : 0 ≤ w') (g : Mor (t.T w).obj (s.T w').obj)
    (h : ∀ᶠ f in Profile.thin q.G, l.SlotOK 0 f → m.SlotOK 0 f →
      ∃ a, l.eval w f ≫ₐ a = g ≫ₐ m.eval w' f)
    {p : Pin} (hp : 0 ≤ p) (fit : p.Fits q) :
    ((t.T w).map (s.T w') g).push (kPin q l w p) ≤ kPin q m w' p
  reflect {r' : ℝ} {s : Tape B.P r'} {m : s.Label q.G} (hm : (Level.lie q).IsTape m)
    {w' : ℝ} (hw' : 0 ≤ w') (g h : Mor (t.T w).obj (s.T w').obj)
    (comm : ∀ᶠ f in Profile.thin q.G, l.SlotOK 0 f → m.SlotOK 0 f →
      ∃ a b, l.eval w f ≫ₐ a = g ≫ₐ m.eval w' f ∧ l.eval w f ≫ₐ b = h ≫ₐ m.eval w' f ∧
        ∃ C : B.R.Bundle, ∃ c : Mor _ C.obj, ShortExactA (bip.lift a b) c)
    {p : Pin} (hp : 0 ≤ p) (fit : p.Fits q) :
    ((t.T w).map (s.T w') g).pull (kPin q m w' p) ⊓
    ((t.T w).map (s.T w') h).pull (kPin q m w' p) = kPin q l w p

class KnobAPI : Prop where
  knob {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
      [T.Valid] [SecondCountableTopology T.K] {q : LieQuotient T.K}
      {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} (hl : (Level.lie q).IsTape l)
      {w : ℝ} (hw : 0 ≤ w) : Knob q l w

lemma _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.knob
    [KnobAPI] [B.Valid] [B.R.NeutralTensor] [T.Valid] [SecondCountableTopology T.K]
    (hl : (Level.lie q).IsTape l) {w : ℝ} (hw : 0 ≤ w) : Knob q l w :=
  KnobAPI.knob hl hw

variable {w : ℝ} {p e : Pin}

lemma Knob.anti (k : Knob q l w) (hp : 0 ≤ p) (fp : p.Fits q) (fe : e.Fits q)
    (le : p ≤ e) : kPin q l w e ≤ kPin q l w p := by
  rw [← sup_eq_right.mpr le, k.sup hp fp (hp.trans le) fe]
  exact inf_le_left

lemma Knob.bot (k : Knob q l w) (hp : 0 ≤ p) (fp : p.Fits q) (le : w ≤ Pin.width p) :
    kPin q l w p = ⊥ := by
  by_contra n
  have h := rk_strictMono (bot_lt_iff_ne_bot.mpr n)
  rw [Sb.rk_bot,k.rank hp fp,max_eq_right (sub_nonpos.mpr le),mul_zero] at h
  exact lt_irrefl _ h

end OAI.NumberTheory.Langlands.BlochKato.TP
