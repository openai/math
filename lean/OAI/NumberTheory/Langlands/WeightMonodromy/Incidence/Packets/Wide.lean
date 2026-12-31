module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Venue
public import OAI.NumberTheory.Langlands.Lifts
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Implementing the height geometry

A finite wide separation condition on the basic parameters, used
for both height and smooth packet constructions.

Under this condition, here we give all inputs to the height loom.
The main sides look at the full distance T; include a neighbor on
each end for mixed erasure; and also sides at intermediate distances
(frames). The main low side is chosen shorter than the main high side,
enabling **exact** weight distribution throughout the test window.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets

open Real

/-- T is the main distance, s is an intermediate scale, R the envelope. -/
structure Wide (T s R : ℝ) : Prop where
  large : 2 ^ 100 ≤ s
  s_le : 10 * s ≤ T
  T_sq : T ^ 2 ≤ R
  R_le : R ≤ exp (s / 1000000)
  rapid_le : (log T)^2 ≤ s / 1000

variable {T s R : ℝ}

namespace Wide

variable (h : Wide T s R)
include h

lemma thousand : 1000 ≤ s := (by norm_num : (1000:ℝ) ≤ 2 ^ 100).trans h.large
lemma T_one : 1 ≤ T := by linarith only [h.s_le, h.thousand]
lemma T_le : 10 * T ≤ R := by growth [h.T_sq, h.s_le, h.thousand]
lemma radius : 2 ^ 100 ≤ R := by linarith only [h.T_le, h.s_le, h.large]
lemma one : 1 ≤ R := by linarith only [h.radius]

lemma tiny : (112 * R ^ 204) * exp (-s/16) ≤ rapid T := by
  growth unfold [rapid] [h.R_le, h.one, h.thousand, h.rapid_le]

lemma small : exp (-s/16) * R ^ 5 ≤ 1 := by growth [h.R_le, h.one, h.thousand]

/-- Board that marks all intervals in a short list; also accepts an
extra set of cuts, e.g. dyadic. -/
lemma board (l : List Seg) (hl : l.length ≤ 6) {extra : Finset ℝ} (he : Count extra R) :
    ∃ M : Board, M.Modest ∧ M.R = R ∧ extra ⊆ M.coarseCuts ∧ ∀ I ∈ l, M.Marks I := by
  classical
  have hc : Count l.toFinset R := by
    have h6 : (l.toFinset.card : ℝ) ≤ 6 := by exact_mod_cast l.toFinset_card_le.trans hl
    exact h6.trans ((show 6 ≤ R + 1 by linarith only [h.radius]).trans (add_one_le_exp _))
  let M : Board := ⟨R, extra ∪ l.toFinset.biUnion Seg.endpoints⟩
  have hc' : Count M.marks (20 * R) :=
    he.union (hc.biUnion (fun I _ => Count.endpoints I))
      (by linarith only [h.one]) (by linarith only [h.one])
  refine ⟨M, ⟨h.one, show 10*R ≤ 20*R by linarith only [h.one], hc'⟩, rfl,
    Finset.subset_union_left.trans M.marks_coarse, fun I hi => ?_⟩
  apply M.marks_of_subset
  exact fun x hx => Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨I, List.mem_toFinset.mpr hi, hx⟩)

end Wide

variable {K K₀ : GField}

lemma d_one (K : GField) : (1 : ℝ) ≤ K.d := by
  rw [← K.card_G]
  exact_mod_cast (show 1 ≤ Nat.card K.G from Nat.card_pos)

lemma d_pos (K : GField) : (0 : ℝ) < K.d := zero_lt_one.trans_le (d_one K)

def fiber (le : K₀ ≤ K) (i : K₀.G) := GField.lifts le {i}

lemma fiber_nonempty (le : K₀ ≤ K) (i) : (fiber le i).Nonempty := by simp [fiber]

lemma fiber_label (le : K₀ ≤ K) (i) :
    ∀ x ∈ fiber le i, GField.res le x = i :=
  fun _ hx => Finset.mem_singleton.mp (GField.mem_lifts.mp hx)

lemma fiber_density (le : K₀ ≤ K) (i) (I : Seg) :
    Side.density ⟨I, fiber le i⟩ = 1 / K₀.d := by
  unfold Side.density
  rw [K.card_G, div_eq_div_iff (d_pos K).ne' (d_pos K₀).ne']
  have hc := GField.card_lifts le {i}
  rw [Finset.card_singleton] at hc
  exact_mod_cast hc

lemma full_density (K : GField) (I : Seg) :
    Side.density (L := K.G) ⟨I, Finset.univ⟩ = 1 := by
  simp [Side.density, ← Nat.card_eq_fintype_card, K.card_G, (d_pos K).ne']

/-- The labels we use qualify for distribution estimates. -/
structure Framed (le : K₀ ≤ K) (R : ℝ) (reg : Finset K.G → Prop) : Prop where
  degree : (K₀.d : ℝ) ≤ R
  fiberReg (i) : reg (fiber le i)
  full : reg Finset.univ

namespace Height

variable (le : K₀ ≤ K) (T s R : ℝ)

def scale (s R : ℝ) : Scale where
  R := R
  τ := exp (-s/16)
  H := exp (s/8)
  d := exp (-s/8)

def labels : Side K₀ → Finset K.G
  | .frame i => fiber le i
  | _ => Finset.univ

def low (a : Side K₀) : Incidence.Side K.G :=
  ⟨⟨a.center T s, a.center T s + 1⟩, labels le a⟩

def high (a : Side K₀) : Incidence.Side K.G :=
  ⟨⟨-(a.center T s + s) - 2, -(a.center T s + s) + 2⟩, labels le a⟩

def bound (K₀ : GField) : ℝ := 16 * K₀.d

lemma bound_large : 16 ≤ bound K₀ := by
  rw [bound]; linarith only [d_one K₀]

lemma labels_ne (a) : (labels le a).Nonempty := by
  cases a <;> simp [labels, fiber_nonempty]

lemma labels_density (a) (I) :
    1 / (K₀.d : ℝ) ≤ Incidence.Side.density ⟨I, labels le a⟩ := by
  have hf : 1 / (K₀.d : ℝ) ≤ 1 := (div_le_one (d_pos K₀)).mpr (d_one K₀)
  cases a
  · exact (fiber_density _ _ _).ge
  · exact hf.trans (full_density _ _).ge
  · exact hf.trans (full_density _ _).ge

lemma low_span (a) : (low le T s a).I.span = 1 := by simp [low, Seg.span]

lemma low_vert (a) :
    exp (low le T s a).I.hi ≤ (2 * K₀.d) * (low le T s a).vert := by
  let Q := low le T s a
  have hd : 1 ≤ K₀.d * Q.density := by
    rw [mul_comm, ← div_le_iff₀ (d_pos K₀)]
    exact labels_density ..
  have hc : exp Q.I.hi ≤ 2 * Q.I.cost := by
    rw [Seg.cost]
    have h2 : 2 * exp Q.I.lo ≤ exp Q.I.hi := by
      apply le_trans (mul_le_mul_of_nonneg_right
        (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le)
      rw [← exp_add, add_comm 1]
      exact le_rfl
    linarith only [h2]
  have hh := mul_le_mul hc hd zero_le_one ((exp_pos _).le.trans hc)
  change exp Q.I.hi ≤ _ * (Q.I.cost * Q.density)
  rw [mul_one] at hh
  refine hh.trans (le_of_eq ?_)
  ring

lemma high_span (a) : (high le T s a).I.span = 4 := by
  dsimp only [high, Seg.span]; ring

lemma high_horiz (a) :
    1 / (K₀.d : ℝ) ≤ (high le T s a).horiz := by
  rw [Incidence.Side.horiz, high_span]
  apply le_trans (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ 4 by norm_num))
  exact mul_le_mul_of_nonneg_left (labels_density ..) (by norm_num)

lemma volume : (scale s R).vol = 1 := by
  simp [Scale.vol, scale, ← exp_add, neg_div]

variable {le T s R} {reg : Finset K.G → Prop}

lemma labels_reg (g : Framed le R reg) (a) : reg (labels le a) := by
  cases a
  · exact g.fiberReg _
  · exact g.full
  · exact g.full

variable (h : Wide T s R)
include h

lemma center_low (a : Side K₀) : 0 ≤ a.center T s := by
  cases a <;> rw [Side.center] <;> linarith only [h.thousand, h.s_le]

lemma center_high (a : Side K₀) : a.center T s ≤ T := by
  cases a <;> rw [Side.center] <;> linarith only [h.thousand, h.s_le]

lemma valid : (scale s R).Valid := by
  refine ⟨h.radius, ?_, h.small, ?_, ?_, ?_, ?_⟩ <;>
    apply exp_le_exp.mpr <;>
    simp only [scale] <;>
    linarith only [h.thousand, h.s_le, h.T_le]

variable (g : Framed le R reg)
include g

lemma low_fit (a) : (scale s R).Low (low le T s a) := by
  let Q := low le T s a
  have ok : Q.Good := ⟨show a.center T s < _ + 1 from lt_add_one _, labels_ne _ _⟩
  have lo : 0 ≤ Q.I.lo := center_low h a
  have hi : Q.I.hi ≤ T + 1 := add_le_add (center_high h a) le_rfl
  refine ⟨ok, (neg_nonpos.mpr ((valid h).R_pos.le)).trans lo,
    hi.trans (show T + 1 ≤ R by linarith only [h.T_le, h.T_one]), ?_, ?_⟩
  · rw [low_span]
    apply le_trans _ h.radius
    growth
  · rw [volume, Incidence.Side.lowOrd, mul_one]
    change (exp (-s/8) / Q.vert)^2 * exp Q.I.hi ≤ exp (-s/16)
    have hv : exp Q.I.hi ≤ _ := low_vert le T s a
    growth [ok.vert_pos, lo.trans ok.pos.lt.le, hv,
      d_pos K₀, g.degree.trans h.R_le, h.thousand]

lemma high_fit (a) : (scale s R).High (high le T s a) := by
  let U := high le T s a
  have ok : U.Good :=
    ⟨show -(a.center T s + s) - 2 < -(a.center T s + s) + 2 by linarith, labels_ne _ _⟩
  have hi : U.I.hi ≤ -s + 2 := by
    change -(_ + s) + 2 ≤ _
    linarith only [center_low h a]
  refine ⟨ok, ?_, hi.trans (show _ ≤ R by linarith only [h.one, h.thousand]), ?_⟩
  · change -R ≤ -(_ + s) - 2
    linarith only [h.s_le, h.thousand, h.T_le, center_high h a]
  · rw [volume, Incidence.Side.highOrd, mul_one]
    change (exp (s/8) / U.horiz)^2 * exp U.I.hi ≤ exp (-s/16)
    growth [ok.horiz_pos, hi, high_horiz le T s a,
      d_pos K₀, g.degree.trans h.R_le, h.thousand]

lemma strong (a b : Side K₀) (hl : a.center T s ≤ b.center T s + 5) :
    (scale s R).Strong (low le T s a) (high le T s b) := by
  let Q := low le T s a
  let U := high le T s b
  have hi : Q.I.hi + U.I.hi ≤ -s + 8 := by
    change _ + 1 + (-(_ + s) + 2) ≤ _
    linarith only [hl]
  have ok : Q.Good := (low_fit h g a).toGood
  have hh : 0 < U.horiz := (high_fit h g b).horiz_pos
  rw [Scale.Strong, volume, mul_one]
  change (exp (s/8) / U.horiz)^3 * exp U.I.hi ≤ exp (-s/16)^2 * (exp (-s/8) / Q.vert)
  growth [ok.vert_pos, ok.vert_lt_exp_hi, hh, hi, high_horiz le T s b,
    d_pos K₀, g.degree.trans h.R_le, h.thousand]

lemma warp : Warp le (bound K₀) T s reg (low le T s) (high le T s) (scale s R) where
  low := low_fit h g
  high := high_fit h g
  lowReg := labels_reg g
  highReg := labels_reg g
  main := strong h g _ _ (by linarith)
  spare := strong h g _ _ le_rfl
  slope_low a x hx := by
    change a.center T s ≤ x ∧ x < a.center T s + 1 at hx
    rw [abs_le]; constructor <;> linarith only [hx]
  slope_high a x hx := by
    change -(_ + s) - 2 ≤ x ∧ x < -(_ + s) + 2 at hx
    rw [abs_le]; constructor <;> linarith only [hx]
  label_low := fiber_label le
  label_high := fiber_label le
  sight x hx t ht := by
    change (T-s)/2 ≤ x ∧ x < (T-s)/2 + 1 at hx
    change -((T-s)/2 + s) - 2 ≤ x-t ∧ x-t < -((T-s)/2 + s) + 2
    constructor <;> linarith only [hx, ht.1, ht.2]
  all := Finset.mem_univ
  vol := volume _ _
  small := by
    change 112 * (R^200 * exp (-s/16)) ≤ rapid T
    apply le_trans _ h.tiny
    rw [← mul_assoc]
    gcongr
    · exact h.one
    · decide
  largeT := h.T_one
  positive := lt_of_lt_of_le (by norm_num) bound_large
  left a := by
    rw [← one_div, div_le_div_iff₀ (high_fit h g a).horiz_pos (by norm_num)]
    have h1 := (div_le_iff₀ (d_pos K₀)).mp (high_horiz le T s a)
    rw [bound]; linarith only [h1]
  right :=
    ((div_le_iff₀ (low_fit h g .main).vert_pos).mpr (low_vert le T s .main)).trans (by
      rw [bound]; linarith only [d_one K₀])
  lower := by
    apply (high_fit h g .main).horiz_le.trans
    rw [high_span]
    linarith only [show 16 ≤ bound K₀ from bound_large]

theorem run {C : Ac.{0}} [Abel C] [Measured C]
    {V A : Type} [Fintype V] [Fintype A] {v : Venue K V A C} {bad}
    (ha : Armed v reg bad T R) :
    ∃ X : C, len C X = 1 ∧ Nonempty (Packet le bad (bound K₀) T s X) := by
  let q a := (low le T s a).I
  let u a := (high le T s a).I
  obtain ⟨M, m, mr, _, marks⟩ :=
    h.board [q .main, q .spare, q (.frame 1), u .main, u .spare, u (.frame 1)]
      (by simp) Count.empty
  apply (warp h g).packet (valid h) ha m mr
  · intro a; apply marks; change q a ∈ _
    cases a
    · change q (.frame 1) ∈ _; simp
    · simp
    · simp
  · intro a; apply marks; change u a ∈ _
    cases a
    · change u (.frame 1) ∈ _; simp
    · simp
    · simp

end Height

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
