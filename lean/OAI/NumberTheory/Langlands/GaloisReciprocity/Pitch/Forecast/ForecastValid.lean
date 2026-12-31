module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Forecast
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.WeatherStep

/-!
# Weather estimates from forecast tables
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

namespace Forecast
variable {w : Window} {T : Table} {C E : ℝ} {s : Scale}

/-- Table increment. -/
def jump (T : Table) (b : Arc) (i : ℤ) (x : ℝ) : ℝ :=
  T b i (2*x) - 2*T b i x

lemma jump_split (f : Forecast w T C E) {a b c} (h : SplitArc a b c)
    (i) {x} (hx : 0 < x) :
    jump T a i x = jump T b i x + jump T c i x := by
  unfold jump
  rw [f.split h i hx,f.split h i (mul_pos (by norm_num) hx)]
  ring

lemma jump_floor (f : Forecast w T C E) (a i) {x} (hx : 0 < x) :
    -E ≤ jump T a i x := by unfold jump; linarith [f.double a i hx]

lemma jump_sub (f : Forecast w T C E) {a b : Arc} (l : a.lo < b.lo) (r : b.hi < a.hi)
    (i) {x} (hx : 0 < x) :
    jump T b i x ≤ jump T a i x + 2*E := by
  have := a.short; have := b.lt
  let c : Arc := ⟨_, _, l, by linarith⟩
  let d : Arc := ⟨_, _, r, by linarith⟩
  let u : Arc := ⟨a.lo, b.hi, by linarith, by linarith⟩
  rw [f.jump_split (show SplitArc a u d from ⟨rfl,rfl,rfl⟩) i hx,
    f.jump_split (show SplitArc u c b from ⟨rfl,rfl,rfl⟩) i hx]
  linarith [f.jump_floor c i hx, f.jump_floor d i hx]

lemma len_le (a : Arc) : a.len ≤ 1 :=
  a.short.trans (by norm_num [bandwidth])

structure Approx (s : Scale) (w : Window) (T : Table) (C E e : ℝ)
    (g : Weather) : Prop extends Forecast w T C E where
  large : s.Large
  price_nonneg (a i x) : 0 ≤ g.price a i x
  overhead : g.overhead = Pitch.overhead w.p w.len
  nonneg : 0 ≤ C
  pos : 0 ≤ e
  cap : C * s.M ≤ octave s.m * e
  err : E ≤ octave s.m * e
  slack : 10 * e ≤ (1/s.M) * s.winterError
  approx (a i) {x} : 0 < x → |(x*a.len)*g.price a i x - T a i x| ≤ x*e

namespace Approx

open ArithmeticIntersections

variable {e : ℝ} {g : Weather} (h : Approx s w T C E e g)
    {a : Arc} {x y : ℝ}
include h

lemma save (ha : 1/s.M ≤ a.len) (hx : 0 < x) :
    x * (10 * e) ≤ x * (a.len * s.winterError) :=
  mul_le_mul_of_nonneg_left
    (h.slack.trans (mul_le_mul_of_nonneg_right ha h.large.winter_pos.le)) hx.le

lemma excess (hx : octave s.m ≤ x) : E ≤ x * e :=
  h.err.trans (mul_le_mul_of_nonneg_right hx h.pos)

lemma slope (a : Arc) (i) (hx : 0 < x) :
    |2*x*a.len*g.delta a i x - jump T a i x| ≤ 4*x*e := by
  have e₀ := abs_le.mp (h.approx a i hx)
  have e₁ := abs_le.mp (h.approx a i (mul_pos (by norm_num : (0:ℝ)<2) hx))
  unfold jump Weather.delta
  rw [abs_le]
  constructor <;> linarith

lemma lower (ha : 1/s.M ≤ a.len) (i) (hx : octave s.m ≤ x) :
    -s.winterError ≤ g.delta a i x := by
  have p := (octave_pos _).trans_le hx
  apply le_of_mul_le_mul_left _ (mul_pos p a.len_pos)
  linarith [h.excess hx,h.save ha p,h.toForecast.jump_floor a i p,
    (abs_le.mp (h.slope a i p)).1,mul_nonneg p.le h.pos]

lemma stair (ha : 1/s.M ≤ a.len) {i j} (hx : octave s.m ≤ x) (n : Ahead w a i j x y) :
    x*g.delta a i x ≤ y*(g.delta a j y + s.winterError) := by
  have p := (octave_pos _).trans_le hx
  have q := p.trans_le n.le
  apply le_of_mul_le_mul_left _ a.len_pos
  have hj : jump T a i x ≤ jump T a j y + E := h.step n
  linarith [h.excess hx,h.save ha q,(abs_le.mp (h.slope a i p)).2,
    (abs_le.mp (h.slope a j q)).1,mul_nonneg p.le h.pos,mul_le_mul_of_nonneg_right n.le h.pos]

lemma near (ha : 1/s.M ≤ a.len) {i j} (hx : octave s.m ≤ x) (n : Ahead w a i j x y)
    (gap : (y-x) * octave s.m ≤ s.M*x) :
    |g.price a i x - g.price a j y| ≤ 1/s.M := by
  have p := (octave_pos _).trans_le hx
  have q := p.trans_le n.le
  have d : (y-x)*C ≤ x*e := by
    apply le_of_mul_le_mul_left _ (octave_pos s.m)
    linarith [mul_le_mul_of_nonneg_right gap h.nonneg, mul_le_mul_of_nonneg_left h.cap p.le]
  have cost : (y-x) * (a.len * C) ≤ x*e :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h.nonneg (len_le a))
      (sub_nonneg.mpr n.le)).trans d

  have ey := mul_le_mul_of_nonneg_right n.le h.pos
  have px := abs_le.mp (h.approx a i p)
  have py := abs_le.mp (h.approx a j q)
  have price : a.len * g.price a i x ≤ a.len*C + e := by
    apply le_of_mul_le_mul_left _ p
    linarith [h.bound a i p]
  have save := h.save ha q
  have p0 := mul_nonneg p.le h.pos
  apply le_trans _ (show s.winterError ≤ 1/s.M from h.large.winter_le.trans <|
    one_div_le_one_div_of_le h.large.pos (by nlinarith [h.large.one]))
  rw [abs_le]
  have e1 := h.excess hx
  constructor
  · have stay := mul_le_mul_of_nonneg_right n.le
      (mul_nonneg a.len_pos.le (h.price_nonneg a i x))
    exact le_of_mul_le_mul_left (by linarith [h.lip n]) (mul_pos q a.len_pos)
  · have loss := mul_le_mul_of_nonneg_left price (sub_nonneg.mpr n.le)
    exact le_of_mul_le_mul_left (by linarith [h.rises n]) (mul_pos q a.len_pos)

lemma margin {b} (guard : s.Guarded b a) (i) (hx : octave s.m ≤ x) :
    b.len * g.defect s b i x ≤ a.len * g.defect s a i x := by
  have p := (octave_pos _).trans_le hx
  have pos := one_div_pos.mpr h.large.pos
  have sub := h.toForecast.jump_sub (show a.lo < b.lo by linarith [guard.left])
    (by linarith [guard.right]) i p
  have len : b.len + 2 * (1/s.M) ≤ a.len := by
    unfold FBand.len; linarith [guard.left,guard.right]
  have save := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right len h.large.winter_pos.le) p.le
  apply le_of_mul_le_mul_left _ p
  unfold Weather.defect
  linarith [(abs_le.mp (h.slope a i p)).1, (abs_le.mp (h.slope b i p)).2,h.excess hx,
    mul_le_mul_of_nonneg_left h.slack p.le,mul_nonneg p.le h.pos]

lemma valid (ha : 1/s.M ≤ g.root.len)
    (deep : g.price g.root 0 (s.Q (s.m^70)) ≤ s.M ^ 61) : g.Valid s where
  width := ha
  price_nonneg _ := h.price_nonneg _ _ _
  lower _ hb i _ hx := h.lower hb i hx
  nested _ hb i j x y hx le gap := by
    rw [h.overhead] at gap
    have n : Ahead w _ i j x y := ⟨(octave_pos _).trans_le hx,le,gap⟩
    exact ⟨h.stair hb hx n, h.near hb hx n⟩
  subarc b _ hx := h.margin b _ hx
  deep := deep

lemma deeper {i j} (hx : octave s.m ≤ x) (n : Ahead w a i j x y) (hy : y ≤ 3*x) :
    g.price a i x ≤ 3 * g.price a j y + (5/a.len)*e := by
  have q := n.pos.trans_le n.le
  have px := (abs_le.mp (h.approx a i n.pos)).2
  have py := (abs_le.mp (h.approx a j q)).1
  have mul := mul_le_mul_of_nonneg_right hy (mul_nonneg a.len_pos.le (h.price_nonneg a j y))
  have div : a.len * (5/a.len) = 5 := mul_div_cancel₀ _ a.len_pos.ne'
  apply le_of_mul_le_mul_left _ (mul_pos n.pos a.len_pos)
  linarith [congrArg (fun t => x*t*e) div, h.excess hx, h.rises n, mul_le_mul_of_nonneg_right hy h.pos]

end Approx
end Forecast
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
