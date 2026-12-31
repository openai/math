module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sampling
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Adapt
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Detect
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Concentration from approximate normalized support at each sample

An experiment (later board or lens) has a fee on a screen, a response
score for each w, and a random objective `sum` additive across cells.
The objective acts on positive tests also on all port extensions; it
and the error variables should be normalized (divide by volume v),
with penalty `v⁻¹ * pay`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

variable {ι : Type} [Fintype ι] {Ω : ι → Type}
variable {p : FinLaw (∀ i, Ω i)} {δ : ℝ}

variable {S : Static} {W : Screen S} {A B : Alphabet}

/-- v = board c or lens c*s. -/
def pen (fee : Fee W) (v : ℝ) (Z : W.Flag B) : EReal :=
  ↑(v⁻¹ : ℝ) * fee.pay Z

structure Meter (A : Alphabet) (W : Screen S) (Ω : ι → Type) where
  tick {B : Alphabet} (f : Port A B) (Z : W.Flag B) (i : ι) (a : Ω i) : ℝ

def Meter.sum (t : Meter A W Ω) (w : ∀ i, Ω i) (f : Port A B) (Z : W.Flag B) : ℝ :=
  ∑ i, t.tick f Z i (w i)

def Meter.expect (t : Meter A W Ω) (p : FinLaw (∀ i, Ω i))
    (f : Port A B) (Z : W.Flag B) : ℝ :=
  p.expect fun w => t.sum w f Z

structure Lot (p : FinLaw (∀ i, Ω i)) (m : ι → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  lt : δ < 1
  replaces : Replaces p
  nonneg (i) : 0 ≤ m i
  small (i) : m i ≤ δ^4
  mass : (∑ i, m i) = 1

structure Experiment (p : FinLaw (∀ i, Ω i)) (δ : ℝ)
    (t : Meter A W Ω) (Y : (∀ i, Ω i) → W.Flag A) (fee : Fee W) (v : ℝ) where
  m : ι → ℝ
  lot : Lot p m δ
  low : (∀ i, Ω i) → ℝ
  high : (∀ i, Ω i) → ℝ
  rank : W.rank = 1
  pos : 0 < v
  total : fee.total ≤ δ^4 * v
  low_exp : p.expect low ≤ 3 * δ^4
  high_exp : p.expect high ≤ 4 * δ^4
  range (w) : (Y w).InRange 0 1
  test (w) {B : Alphabet} (f : Port A B) (Z : W.Flag B) (hz : Z.InRange 0 1) :
    ↑(t.sum w f Z - (W.run f (Y w)).pair Z - low w : ℝ) ≤ pen fee v Z
  self (w) :
    pen fee v (Y w) ≤
      ↑(t.sum w (.refl A) (Y w) - (Y w).pair (Y w) + high w : ℝ)
  lip (i) (a) (u w : ∀ i, Ω i) (h : ∀ j, j ≠ i → u j = w j) :
    t.tick (.refl A) (Y u) i a - t.tick (.refl A) (Y w) i a ≤ 4 * (m i)^2

structure Won (p : FinLaw (∀ i, Ω i)) (δ : ℝ)
    (t : Meter A W Ω) (Y : (∀ i, Ω i) → W.Flag A)
    (fee : Fee W) (v : ℝ) (w : ∀ i, Ω i) : Prop where
  close : p.expect (fun u => dist (Y u) (Y w)) ≤ 15 * δ
  test {B : Alphabet} (f : Port A B) (Z : W.Flag B) (hz : Z.InRange 0 1) :
    ↑(t.expect p f Z - (W.run f (Y w)).pair Z - 18 * δ : ℝ) ≤ pen fee v Z
  self :
    pen fee v (Y w) ≤
      ↑(t.expect p (.refl A) (Y w) - (Y w).pair (Y w) + 115 * δ : ℝ)

/-- Background Lipschitz estimate. -/
def LipLaw : Prop :=
  ∀ {S : Static} {W : Screen S}, W.rank = 1 →
  ∀ {A B} (f : Port A B) (U V : W.Flag A) (Z : W.Flag B), Z.InRange 0 1 →
    (W.run f U).pair Z - (W.run f V).pair Z ≤ dist U V

theorem coe_expect_le {X : Type*} (q : FinLaw X) {g : X → ℝ} {c : EReal}
    (h : ∀ x ∈ q.support, (↑(g x) : EReal) ≤ c) :
    (↑(q.expect g) : EReal) ≤ c := by
  obtain ⟨x,hx,le⟩ := q.support.exists_max_image g q.support_nonempty
  exact (EReal.coe_le_coe (q.expect_le le)).trans (h x hx)

namespace Experiment

variable {t : Meter A W Ω} {Y : (∀ i, Ω i) → W.Flag A}
variable {fee : Fee W} {v : ℝ}

variable (e : Experiment p δ t Y fee v)
include e

theorem fixed (f : Port A B) (Z : W.Flag B) (hz : Z.InRange 0 1) :
    ↑(t.expect p f Z - p.expect (fun u => (W.run f (Y u)).pair Z) - 3 * δ^4 : ℝ) ≤
      pen fee v Z := by
  have h := coe_expect_le p (fun w _ => e.test w f Z hz)
  rw [p.expect_sub, p.expect_sub] at h
  exact le_trans (EReal.coe_le_coe (sub_le_sub_left e.low_exp _)) h

def residual (w : ∀ i, Ω i) : ℝ :=
  (t.sum w (.refl A) (Y w) - t.expect p (.refl A) (Y w)) + e.high w

theorem residual_expect : p.expect e.residual ≤ 8 * δ^4 := by
  have h := adapt e.lot.replaces (fun i a w => t.tick (.refl A) (Y w) i a)
    e.m e.lot.nonneg e.lot.small e.lot.mass e.lip
  unfold residual
  rw [p.expect_add]
  exact (add_le_add h e.high_exp).trans (by linarith)

theorem success (lip : LipLaw) :
    Likely p δ (Won p δ t Y fee v) := by
  have h := detect e.lot.pos e.lot.lt (fun u w => (Y u).pair (Y w))
    (fun u w => dist (Y u) (Y w))
    (fun u w => by rw [Score2.dist_eq, Score.d2_sq (Y u).l2 (Y w).l2]; ring)
    (fun u w => by
      have h := lip e.rank (.refl A) (Y w) (Y u) _ (e.range w)
      rwa [Rack.run_refl, Rack.run_refl, dist_comm] at h)
    e.residual
    (fun w => by
      have h := EReal.coe_le_coe_iff.mp
        ((e.fixed (.refl A) _ (e.range w)).trans (e.self w))
      simp_rw [Rack.run_refl] at h
      unfold residual
      linarith)
    e.residual_expect
  refine h.mono fun w ⟨hr, hd⟩ => ⟨hd, ?_, ?_⟩
  · intro B f Z hz
    have h := (p.expect_mono (fun u _ => lip e.rank f (Y u) (Y w) Z hz)).trans hd
    rw [p.expect_sub, p.expect_const] at h
    have hδ : δ^4 ≤ δ := pow_le_of_le_one e.lot.pos.le e.lot.lt.le (by decide)
    exact le_trans (EReal.coe_le_coe (by linarith)) (e.fixed f Z hz)
  · unfold residual at hr
    exact (e.self w).trans (EReal.coe_le_coe (by linarith))

end Experiment
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
