module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# High/low charges by a single metric

Variant of Paper 4 §§51.5–7. Use a single mass calculation for both high and
low. Each nonterminal signature gives a high branch (slope W) continuing by
a low branch; crossover values distinct. Perturb and use chunks as in saturation.
Here we reduce support to standard maximal tie tests.

Work in *mask power* units for the slope and cost (rescaling vertically).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

inductive Shade (I : Type*) [Top I] where
| hi (i : I) (e : i ≠ ⊤)
| lo (i : I) (e : i ≠ ⊤)
| tip

variable {I : Type*} [LinearOrder I] [OrderTop I]

def Shade.idx : Shade I → I
| .hi i _ => i
| .lo i _ => i
| .tip => ⊤

instance : Nonempty (Shade I) := ⟨.tip⟩

structure Flare (I : Type*) [LinearOrder I] [OrderTop I] where
  t : I → ℝ
  y : I → ℝ -- switch value is −y
  w : ℝ -- reciprocal of high slope
  D : ℝ
  slack : ℝ
  small : 0 < slack
  tiny : slack ≤ 1/128
  slim : 0 < w
  thin : w ≤ 1
  vast : 2 ≤ D
  last : t ⊤ = 0
  drop {i j} : i < j → 4 * (t j + 1) ≤ t i + 1
  switch (i) : 4*slack ≤ y i
  early (i j) : y i * (t j+1) ≤ 1/32
  gaps {i j} : i < j → y i + 8 * slack ≤ y j

namespace Flare
variable (f : Flare I)
open Shade

def off (i) := f.y i * (f.t i - f.w)

def toll (x : I → ℝ) : Shade I → ℝ
| .hi i _ => (x i - f.t i) / f.w
| .lo i _ => (x i - f.t i - f.off i) / f.t i
| .tip => f.D - 1


theorem three {i} (h : i ≠ ⊤) : 3 ≤ f.t i := by
  linarith only [f.last, f.drop (lt_top_iff_ne_top.mpr h)]

theorem pos {i} (h : i ≠ ⊤) : 0 < f.t i := by linarith only [f.three h]

theorem y_small (i) : f.y i ≤ 1/32 := by simpa [f.last] using f.early i ⊤

theorem off_small (i) : f.off i ≤ 1/32 :=
  (mul_le_mul_of_nonneg_left (by linarith only [f.slim] : f.t i - f.w ≤ f.t i + 1)
    (by linarith only [f.small, f.switch i])).trans (f.early i i)

theorem off_big {i} (h : i ≠ ⊤) : 0 < f.off i :=
  mul_pos (by linarith only [f.switch i,f.small])
    (by linarith only [f.three h, f.thin])

theorem slim_tiny {i} (h : i ≠ ⊤) : f.slack * f.t i ≤ 1/32 := by
  refine le_trans ?_ (f.early i i)
  exact mul_le_mul (by linarith only [f.switch i, f.small]) (by linarith)
    (f.pos h).le (by linarith only [f.switch i, f.small])

/-- Toll hall, certified by its floor value b. -/
structure Glow (x : I → ℝ) (b : ℝ) : Prop where
  floor (c) : b ≤ f.toll x c
  lit : ∃ i, x i = 0
  nonneg (i) : 0 ≤ x i

def hot (x : I → ℝ) (b : ℝ) (c : Shade I) : Prop :=
  f.toll x c ≤ b + f.slack

/-- Near the minimal standard branch at scale s. -/
def near (x : I → ℝ) (s : ℝ) (i : I) : Prop :=
  ∀ j, x i - s * f.t i ≤ x j - s * f.t j + s/4

namespace Glow

variable {f} {x : I → ℝ} {b : ℝ} (g : f.Glow x b) {i : I} {e : i ≠ ⊤} {c : Shade I}
include g

lemma hi (i : I) (e : i ≠ ⊤) : b*f.w ≤ x i - f.t i :=
  (le_div_iff₀ f.slim).mp (g.floor (.hi i e))

lemma lo (i : I) (e : i ≠ ⊤) : b*f.t i ≤ x i - f.t i - f.off i :=
  (le_div_iff₀ (f.pos e)).mp (g.floor (.lo i e))

lemma top : b ≤ f.D-1 := g.floor tip

lemma hi_y (h : f.hot x b (.hi i e)) : b + f.y i ≤ 2 * f.slack := by
  have p := (div_le_iff₀ f.slim).mp h
  have q := g.lo i e
  unfold off at q
  apply le_of_mul_le_mul_right _ (show 0 < f.t i - f.w by linarith only [f.three e,f.thin])
  linarith only [p,q,mul_le_mul_of_nonneg_left
    (by linarith only [f.three e, f.thin] : f.w ≤ 2 * (f.t i - f.w)) f.small.le]

lemma lo_y (h : f.hot x b (.lo i e)) : -(2 * f.slack) ≤ b + f.y i := by
  have p := (div_le_iff₀ (f.pos e)).mp h
  have q := g.hi i e
  unfold off at p
  apply le_of_mul_le_mul_right _ (show 0 < f.t i - f.w by linarith only [f.three e,f.thin])
  linarith only [p,q,mul_le_mul_of_nonneg_left
    (by linarith only [f.three e, f.thin] : f.t i ≤ 2 * (f.t i - f.w)) f.small.le]

lemma negative (h : f.hot x b (.hi i e)) : b < 0 := by
  linarith only [g.hi_y h, f.switch i, f.small]

lemma bright (h : f.hot x b (.lo i e)) : -1/8 ≤ b := by
  linarith only [g.lo_y h, f.y_small i, f.tiny]

omit g in
lemma no_tip (hb : b ≤ 0) : ¬f.hot x b tip := by
  unfold hot toll
  linarith only [hb,f.vast,f.tiny]

lemma high_l (hb : b ≤ 0) (i) : b*f.w ≤ x i - f.t i := by
  by_cases h : i = ⊤
  · subst i
    rw [f.last, sub_zero]
    exact (mul_nonpos_of_nonpos_of_nonneg hb f.slim.le).trans (g.nonneg _)
  exact g.hi i h

lemma terminal (hb : -1/8 ≤ b) : x ⊤ = 0 := by
  obtain ⟨i,h⟩ := g.lit
  by_cases e : i = ⊤
  · exact e ▸ h
  linarith only [mul_le_mul_of_nonneg_right hb f.slim.le, g.hi i e, h, f.three e,f.thin]

lemma high_top (hb : b ≤ 0) (h : -1/8 ≤ b) : f.near x 1 ⊤ := by
  intro j
  linarith only [mul_le_mul_of_nonneg_right h f.slim.le, g.terminal h, g.high_l hb j,f.last,f.thin]

lemma high (hb : b ≤ 0) (h : f.hot x b c) : f.near x 1 c.idx := by
  intro j
  have l := g.high_l hb j
  cases c with
  | hi i e =>
    simp only [idx]
    linarith only [l,(div_le_iff₀ f.slim).mp h,f.tiny,mul_le_of_le_one_right f.small.le f.thin]
  | lo i e =>
    simp only [idx]
    have bw : b*f.t i ≤ b*f.w := mul_le_mul_of_nonpos_left
      (by linarith only [f.three e,f.thin]) hb
    linarith only [l,(div_le_iff₀ (f.pos e)).mp h,bw,f.off_small i,f.slim_tiny e]
  | tip => exact (no_tip hb h).elim

variable {s : ℝ}

lemma low_l (hs : s ≤ b+1+f.slack) (i) : -1/32 ≤ x i - s*f.t i := by
  by_cases h : i = ⊤
  · subst i
    linarith only [f.last, g.nonneg ⊤, show s*f.t ⊤ = 0 by rw [f.last,mul_zero]]
  linarith only [g.lo i h, f.off_big h, f.slim_tiny h, mul_le_mul_of_nonneg_right hs (f.pos h).le]

lemma low_top (hb : 0 ≤ b) (hl : b+1 ≤ s) (hs : s ≤ b+1+f.slack) :
    f.near x s ⊤ := by
  intro j
  rw [g.terminal (by linarith only [hb]), f.last,mul_zero]
  linarith only [g.low_l hs j, hb,hl]

lemma low (hb : 0 ≤ b) (hl : b+1 ≤ s) (hs : s ≤ b+1+f.slack) (h : f.hot x b c) :
    f.near x s c.idx := by
  cases c with
  | hi i e => exact ((g.negative h).not_ge hb).elim
  | lo i e =>
    intro j
    simp only [idx]
    linarith only [mul_le_mul_of_nonneg_right hl (f.pos e).le,(div_le_iff₀ (f.pos e)).mp h,
      f.off_small i,f.slim_tiny e,g.low_l hs j,hb,hl]
  | tip => exact g.low_top hb hl hs

private noncomputable def dst (f : Flare I) (b : ℝ) : Shade I → I
  | .hi i _ => i
  | .lo i _ => if b + f.y i ≤ 2 * f.slack then ⊤ else i
  | .tip => ⊤

private lemma dst_near (hb : b ≤ 0) (h : f.hot x b c) : f.near x 1 (dst f b c) := by
  cases c with
  | hi i e => exact g.high hb h
  | lo i e =>
    rw [dst]
    split
    · exact g.high_top hb (g.bright h)
    exact g.high hb h
  | tip => exact g.high hb h

private lemma dst_hi {j : I} {e' : j ≠ ⊤} (h : f.hot x b (.hi i e)) :
    i ≠ dst f b (.lo j e') := by
  rw [dst]
  split
  · exact e
  · next n => rintro rfl; exact n (g.hi_y h)

private lemma dst_inj (hb : b ≤ 0) {d} (hc : f.hot x b c) (hd : f.hot x b d)
    (E : dst f b c = dst f b d) : c = d := by
  cases c <;> cases d
  all_goals first | exact (no_tip hb hc).elim | exact (no_tip hb hd).elim | skip
  · exact Shade.hi.injEq .. |>.mpr E
  · exact (g.dst_hi hc E).elim
  · exact (g.dst_hi hd E.symm).elim
  · rename_i i ii j ij
    rw [Shade.lo.injEq]
    rw [dst,dst] at E
    split_ifs at E with h h'
    · rcases lt_trichotomy i j with l|e|l
      · linarith only [g.lo_y hc, f.gaps l,h',f.small]
      · exact e
      · linarith only [g.lo_y hd, f.gaps l,h,f.small]
    · exact (ij E.symm).elim
    · exact (ii E).elim
    exact E

lemma idx_inj (hb : 0 ≤ b) {d} (hc : f.hot x b c) (hd : f.hot x b d)
    (E : c.idx = d.idx) : c = d := by
  cases c <;> cases d
  all_goals first
    | exact ((g.negative hc).not_ge hb).elim
    | exact ((g.negative hd).not_ge hb).elim
    | rfl
    | skip
  · exact Shade.lo.injEq .. |>.mpr E
  · rename_i i ii; exact (ii E).elim
  · rename_i j ij; exact (ij E.symm).elim

variable {N : ℕ} {hall : Finset (Shade I)}

/-- The mixed tie count; maximal color-count is in either a standard shallow tie
or the deepest terminal tie, with all active colors incident to that tie. In the
deep case `tip` occurs. -/
theorem count
    (L : ℝ → Finset I)
    (law : ∀ s ∈ Set.Icc 1 f.D,
      (∀ i, f.near x s i → i ∈ L s) ∧ (L s).card ≤ N)
    (h : ∀ c ∈ hall, f.hot x b c) :
    hall.card ≤ N ∧
    (hall.card = N →
      (tip ∉ hall ∧ b ≤ 0 ∧ (L 1).card = N) ∨
      (tip ∈ hall ∧ f.D - 1 ≤ b + f.slack ∧ (L f.D).card = N)) := by
  have d : 1 ≤ f.D := by linarith only [f.vast]
  rcases le_total b 0 with hb|hb
  · obtain ⟨l,u⟩ := law 1 ⟨le_rfl,d⟩
    have p : hall.card ≤ (L 1).card := Finset.card_le_card_of_injOn (dst f b)
      (fun c hc => l _ (g.dst_near hb (h c hc)))
      (fun c hc d hd => g.dst_inj hb (h c hc) (h d hd))
    exact ⟨p.trans u, fun e =>
      .inl ⟨fun m => no_tip hb (h _ m),hb,by omega⟩⟩
  · let S := hall.image idx
    have eS : S.card = hall.card := Finset.card_image_iff.mpr
      (fun c hc d hd => g.idx_inj hb (h c hc) (h d hd))
    have inc {s} (hl : b+1 ≤ s) (hs : s ≤ b+1+f.slack) (sd : s ≤ f.D) :
        S ⊆ L s := by
      intro i hi
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hi
      exact (law s ⟨by linarith,sd⟩).1 _ (g.low hb hl hs (h c hc))
    have hs : b+1 ≤ b+1+f.slack := by linarith only [f.small]
    have sd : b+1 ≤ f.D := by linarith only [g.top]
    obtain ⟨l,u⟩ := law (b+1) ⟨by linarith,sd⟩
    refine ⟨eS ▸ (Finset.card_le_card (inc le_rfl hs sd)).trans u, fun e => .inr ?_⟩
    have m := l ⊤ (g.low_top hb le_rfl hs)
    rw [← Finset.eq_of_subset_of_card_le (inc le_rfl hs sd) (by omega)] at m
    have mt : tip ∈ hall := by
      obtain ⟨c,hc,ec⟩ := Finset.mem_image.mp m
      cases c with
      | hi i e => exact (e ec).elim
      | lo i e => exact (e ec).elim
      | tip => exact hc
    have bD : f.D - 1 ≤ b+f.slack := h _ mt
    refine ⟨mt, bD, le_antisymm (law _ ⟨d,le_rfl⟩).2 ?_⟩
    rw [← e, ← eS]
    exact Finset.card_le_card (inc sd (by linarith) le_rfl)
