module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Canvas
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Support
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Pool
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound

/-!
# Support in the pooled screen

Compute the sampling objectives. For the board, recombine via the grid.
For the lenses, recombine then take the pooled sight (area-weighted).
Both objectives become a single pairing, up to a known factor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Canvas

variable {g : Geo} {H : Box} (c : Canvas g H) {A B : Alphabet}

/-- Grid projection commutes with reducing from the board. -/
lemma proj_reduce (hf : g.F.SlotLaw) (j) :
    (c.proj j).comp (g.F.reduce (g.box .high H)) = g.F.reduce (c.cell j) :=
  hf.crop_reduce _

variable (R : ℝ) (q : (g.F.slot (g.box .high H)).Flag A)

lemma boardPair (hf : g.F.SlotLaw) (p : Port A B) (Z : g.F.board.Flag B) :
    (c.plan R q).boardPair p Z =
      screenObj (g.F.reduce (g.box .high H)) q p Z := by
  let X := g.box .high H
  let x := (g.F.slot X).run p q
  let f j := ((g.F.slot (c.cell j)).run p ((c.proj j).flag q)).pair
    ((g.F.reduce (c.cell j)).flag Z)
  rw [Surface.Plan.boardPair, plan_c]
  change ∑ i, (c.μ / c.n / c.μ) * c.law.expect (fun a => f (i,a)) =
    x.pair ((g.F.reduce X).flag Z)
  rw [← Finset.mul_sum, c.sum_expect f, Finset.sum_div, Finset.mul_sum,
    (hf.split c.grid.partition).pair_eq]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have e : ((c.proj j).flag x).pair ((c.proj j).flag ((g.F.reduce X).flag Z)) = f j := by
    rw [← Beam.flag_comp, proj_reduce c hf, show x = (g.F.slot X).run p q from rfl, Beam.flag_run]
  change _ = _ * (((c.proj j).flag x).pair ((c.proj j).flag ((g.F.reduce X).flag Z)))
  rw [e, Shape.weights, c.mass, box_high_mass, μ]
  have := H.moment_pos
  have := c.n_pos'
  have := c.k_pos'
  field_simp

section Lens

variable {Y : Shape g.K} {t : Pool g.F (g.box .high H) Y}

lemma lensPair (hf : g.F.Sound) (ht : t.Valid)
    (hs : ∀ i, Strips (t.shot i) (g.box .high H) Y c.cell)
    (p : Port A B) (Z : (g.F.slot Y).Flag B) :
    (c.plan R q).lensPair Y t.shot p Z =
      t.factor * screenObj t.right (t.left.flag q) p Z := by
  let X := g.box .high H
  let x := (g.F.slot X).run p q
  let f j i := ((g.F.left (t.shot i) (c.cell j) Y).flag
    ((g.F.slot (c.cell j)).run p ((c.proj j).flag q))).pair
      ((g.F.right (t.shot i) (c.cell j) Y).flag Z)

  have e (i) : (t.shot i).area X Y *
      ((t.res i).flag (t.left.flag x)).pair ((t.res i).flag (t.right.flag Z)) =
      ∑ j, (t.shot i).area (c.cell j) Y * f j i := by
    rw [ht.res_left, ht.res_right, (hs i).pair hf.toFocusLaw hf.toSlotLaw c.grid.partition]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show x = (g.F.slot X).run p q from rfl, Beam.flag_run]

  let g₀ j := ∑ i, ((t.shot i).area (c.cell j) Y / (c.μ * Y.mass)) * f j i
  rw [Surface.Plan.lensPair, c.plan_c, screenObj, ← Beam.flag_run, Pool.factor,
    div_mul_eq_mul_div]
  change ∑ i, c.law.expect (fun a => g₀ (i,a)) =
    t.total * (t.left.flag x).pair (t.right.flag Z) / (X.mass * Y.mass)
  rw [c.sum_expect g₀, ht.pair_eq]
  rw [Finset.sum_congr rfl (fun i _ => e i)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset t.ι))]
  simp only [g₀, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_eq_mul_div, div_div, show c.μ * Y.mass * c.k = X.mass * Y.mass by
    rw [μ, show X.mass = H.moment from box_high_mass ..]
    field_simp [c.k_pos'.ne']]

/-- Data required to also target the chosen lenses, for any plan under budget. -/
structure Aim (R δ : ℝ) (t : Pool g.F (g.box .high H) Y) : Prop
    extends t.Valid where
  side : Y.side = .low
  active : Y.Active
  short : Y.Short
  apart : (g.box .high H).Apart Y
  spray : Shot.Spray t.shot g.K
  small : Y.otherMass ≤ δ^4 * c.μ
  energy : Y.energy ≤ δ^4 * c.μ * Y.mass
  large : R ≤ δ^4 * Y.mass
  strips (i) : Strips (t.shot i) (g.box .high H) Y c.cell
  cell (j) {B : Alphabet} (x : (g.F.slot (c.cell j)).Cut B) :
    |(∑ i, (t.shot i).area (c.cell j) Y *
        rk ((g.F.left (t.shot i) (c.cell j) Y).cut x)) - (c.cell j).mass * Y.mass * rk x| ≤
      δ^4 * (c.cell j).mass * Y.mass
  slot {B : Alphabet} (x : (g.F.slot Y).Cut B) :
    |(∑ i, (t.shot i).area (g.box .high H) Y *
        rk ((g.F.right (t.shot i) (g.box .high H) Y).cut x)) - H.moment * Y.mass * rk x| ≤
      δ^4 * H.moment * Y.mass

variable {c R q} {s : Scale} {δ : ℝ}

lemma Ready.target (h : c.Ready R q s δ) (hf : g.F.Sound) (ht : c.Aim R δ t) :
    (c.plan R q).Target δ Y t.shot where
  pos := ht.active.pos
  side := ht.side
  reg := ht.active.reg
  short := ht.short
  short_cell i a := (c.grid.block _).short
  apart i a := by
    change (c.cell (i,a)).Apart Y
    filter_upwards [ht.apart, c.grid.partition.mask (i,a)] with z h₁ h₂
    by_cases h0 : (c.cell (i,a)).thick z = 0
    · exact Or.inl h0
    rw [h₂ h0]
    exact h₁
  spray := ht.spray
  small := c.plan_c R q ▸ ht.small
  energy := c.plan_c R q ▸ ht.energy
  budget := by
    rw [plan_c, mul_right_comm]
    exact h.budget.trans (mul_le_mul_of_nonneg_right (by linarith [ht.large]) c.μ_pos.le)
  left i a _ x := by
    have he := ht.cell (i,a) x
    rw [c.mass] at he
    exact he
  right x := by
    rw [plan_c]
    let f j := ∑ i, (t.shot i).area (c.cell j) Y *
      rk ((g.F.right (t.shot i) (c.cell j) Y).cut x)
    have e := ht.slot x
    simp_rw [fun i => (ht.strips i).rk_right hf.toFocusLaw hf.toSlotLaw x] at e
    rw [Finset.sum_comm] at e
    change |(∑ i, c.law.expect fun a => f (i,a)) - _| ≤ _
    rw [c.sum_expect f, μ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, abs_div,
      abs_of_pos c.k_pos', ← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right e c.k_pos'.le

end Lens

/-- Successful board projection. -/
structure Win (s : Scale) (δ : ℝ) (z : g.F.board.Flag A) : Prop where
  activated : s.Activated g R z
  support : Supported (g.F.cost .high) δ R (2*R / c.μ)
    (screenObj (g.F.reduce (g.box .high H)) q) z

/-- Combined lens objective. -/
def lensObj {Y} (t : Pool g.F (g.box .high H) Y) : Objective (g.F.slot Y) A :=
  fun p Z => t.factor * screenObj t.right (t.left.flag q) p Z

/-- Simultaneous success. -/
structure Double (s : Scale) (δ : ℝ) {Y} (t : Pool g.F (g.box .high H) Y)
    (z : g.F.board.Flag A) : Prop extends c.Win R q s δ z where
  lens : Supported (g.F.fee Y) δ R (2*R / (c.μ * Y.mass)) (lensObj q t)
    ((g.F.reduce Y).flag z)

namespace Ready

variable {c R q} {s : Scale} {δ : ℝ} (h : c.Ready R q s δ)
  (hf : g.F.Sound)
include h hf

lemma win {d : (c.plan R q).Draw} (hd : d.Good δ (1+δ)) :
    c.Win R q s δ d.y := by
  refine ⟨h.activated hd, ⟨?_, hd.range, h.radius,
    div_nonneg (mul_nonneg (by norm_num) h.radius.le) c.μ_pos.le⟩⟩
  have e : ((c.plan R q).boardPair : Objective _ A) = @screenObj _ _ _ _ (g.F.reduce _) q := by
    funext B p Z
    exact c.boardPair R q hf.toSlotLaw p Z
  rw [← e, ← c.plan_c R q]
  exact hd.support

lemma board (sample : g.F.Sampling) : ∃ z, c.Win R q s δ z := by
  obtain ⟨_, hd⟩ := sample.board _ _ h.valid
  exact ⟨_, h.win hf hd⟩

lemma both {Y} {t : Pool g.F (g.box .high H) Y}
    (sample : g.F.Sampling) (ht : c.Aim R δ t) :
    ∃ z, c.Double R q s δ t z := by
  obtain ⟨d, hd, hl⟩ := sample.lens _ _ h.valid Y t.shot (h.target hf ht)
  refine ⟨_, h.win hf hd, ⟨?_, (g.F.reduce Y).flag_inRange hd.range, h.radius,
    div_nonneg (mul_nonneg (by norm_num) h.radius.le)
      (mul_nonneg c.μ_pos.le Y.mass_nonneg)⟩⟩
  have e : ((c.plan R q).lensPair Y t.shot : Objective _ A) = @lensObj _ _ _ q _ t := by
    funext B p Z
    exact c.lensPair R q hf ht.toValid ht.strips p Z
  rw [← e, ← c.plan_c R q]
  exact hl

end Ready
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Canvas
