module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Packet
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Paint
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.EvalBasic
import OAI.NumberTheory.Langlands.Book.Book
import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.RelA.Rank

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

/-! # The energy arena -/

section
open Real

open WeightMonodromy.LT.Corner

structure Arena (p : Scale) where
  Λ : Type
  Ω : Type
  [finite : Finite Ω]
  [nonempty : Nonempty Ω]
  m : Marks Λ
  w : Play Ω Λ
  r : ℝ
  ready : w.Ready m p.ε p.g r
  stage : Panel.Normal Ω r
  sparse : stage.panel.Sparse
  mirrors : Mirrors stage.panel
  pkt : Packet p m stage.X

attribute [instance] Arena.finite Arena.nonempty

namespace Arena
variable {p : Scale} (a : Arena p)

abbrev C := a.stage.C
abbrev D := a.stage.D
abbrev X := a.stage.X
abbrev P := a.stage.panel
abbrev root := a.P.J a.X
abbrev F := Flag a.root

abbrev lo (j) := a.P.J.layoutMap (a.pkt.low j).lay
abbrev hi (i) := a.P.J.layoutMap (a.pkt.high i).lay
abbrev edge (j i) := a.P.J.layoutMap (a.pkt.edge j i)

theorem size : len a.D a.root ≤ 16 := by rw [a.P.len_J, a.stage.len_X]; norm_num

private theorem fine {I : Type} {L : Layout a.X I} (h : L.defect (len a.C) ≤ p.err) :
    L.Fine p.η := ⟨p.ηp, p.η_le, by rw [a.stage.len_X]; norm_num, h⟩

theorem low_fine (j) : (a.pkt.low j).lay.Fine p.η := a.fine (a.pkt.low_ok _)
theorem high_fine (i) : (a.pkt.high i).lay.Fine p.η := a.fine (a.pkt.high_ok _)
theorem edge_fine (j i) : (a.pkt.edge j i).Fine p.η := a.fine (a.pkt.edge_ok _ _)

theorem lo_ok (j) : Ready p.b p.δ (a.lo j) :=
  ready_map a.P a.stage.len_X.le (a.low_fine j) p.bp.le

theorem hi_ok (i) : Ready p.b p.δ (a.hi i) :=
  ready_map a.P a.stage.len_X.le (a.high_fine i) p.bp.le

theorem edge_ok (j i) : Ready p.b p.δ (a.edge j i) :=
  ready_map a.P a.stage.len_X.le (a.edge_fine j i) p.bp.le

theorem left (j i) : (a.edge j i).Refines (len a.D) (a.lo j) Prod.fst (p.δ^2) :=
  refines_map a.P (a.pkt.left j i)
theorem right (j i) : (a.edge j i).Refines (len a.D) (a.hi i) Prod.snd (p.δ^2) :=
  refines_map a.P (a.pkt.right j i)

def inputs (j) (t : (a.pkt.low j).idx) := a.w.x ((a.pkt.low j).label t)

def signal (j : Fin p.N) : a.F := a.P.eval (a.pkt.low j).lay (a.inputs j)

/-- Low inputs clipped at the root. -/
def x (j : Fin p.N) : a.F := shade p.b (a.signal j)

/-- Trial of a common book point. -/
def trial (z : BookPoint a.Ω) : a.F := shade p.b (a.P.book a.X z)

theorem band_x (j) : Band p.b (a.x j) := shade_band p.bp.le _
theorem band_trial (z) : Band p.b (a.trial z) := shade_band p.bp.le _

end Arena
end

/-! # Book norm calculations -/

section
open Real WeightMonodromy.LT.Corner
open scoped Ac

namespace Arena
variable {p : Scale} (a : Arena p)

theorem bulk {I : Type} [Fintype I] {L : Layout a.X I} (h : L.Fine p.η) :
    |(∑ i, len a.C (L.split.block i).obj) - 1| ≤ p.err := by
  change |(∑ i, (len a.C).sb (L.split.block i)) - 1| ≤ p.err
  rw [← L.split.len_eq, ← a.stage.len_X]
  exact (L.pack.variation_le_defect _).trans h.defect

variable {z : BookPoint a.Ω}

theorem calm (j) : a.P.Calm (a.inputs j) 1 := by
  refine ⟨by norm_num, fun i => ?_⟩
  rw [a.P.amp_le_iff, a.stage.rate_eq, inputs, a.ready.ex]
  norm_num

theorem amp_u : a.P.amp a.w.u ≤ 1 := by
  rw [a.P.amp_le_iff, a.stage.rate_eq, a.ready.eu]; norm_num

theorem amp_v : a.P.amp a.w.v ≤ 1 := by
  rw [a.P.amp_le_iff, a.stage.rate_eq, a.ready.ev, one_pow]
  exact ⟨by norm_num, p.unit⟩

variable [Panel.BookAPI] (Z : a.C)

theorem checks : a.w.Checks a.m p.ε p.g (len a.C Z) (a.P.book Z) :=
  a.ready.checks ((len a.C).nonneg Z) _ (by rw [a.P.book_rate, a.stage.rate_eq]) (a.sparse _)

theorem norm_square :
    dist (a.P.book Z z) 0 ^ 2 = len a.C Z * (a.r * z.energy) := by
  rw [Book.dist_zero_sq, a.P.book_rate, a.stage.rate_eq, mul_assoc]

theorem norm_x (l) :
    dist (a.P.book Z (a.w.x l)) 0 ^ 2 = len a.C Z := by
  rw [a.norm_square, a.ready.ex, mul_one]

theorem base_norm :
    dist (a.P.book a.X z) 0 = a.P.amp z := by
  apply (sq_eq_sq₀ dist_nonneg (a.P.amp_nonneg z)).mp
  rw [a.norm_square, a.P.sq_amp, a.stage.rate_eq, a.stage.len_X, one_mul]

omit [Panel.BookAPI] in
theorem shade_norm {b : ℝ} (hb : 0 ≤ b)
    {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D] {X : D}
    (x : Flag X) : dist (shade b x) 0 ≤ dist x 0 := by
  have h : Band b (0 : Flag X) := Band.zero hb
  have hh : shade b (0 : Flag X) = 0 := by
    rw [shade, send, RelA.refl_pushScore, inf_eq_left.mpr (show (0:Flag X) ≤ Score2.constant b from h.2)]
    apply sup_eq_left.mpr
    exact h.1
  simpa only [hh] using shade_dist b x 0

theorem trial_v :
    dist (a.trial a.w.v) 0 ^ 2 ≤ p.g := by
  refine (pow_le_pow_left₀ dist_nonneg (shade_norm p.bp.le _) 2).trans ?_
  rw [a.norm_square, a.stage.len_X, one_mul, a.ready.ev]

variable [Panel.EvalAPI]

theorem signal_norm (j) : dist (a.signal j) 0 ≤ 2 := by
  have h := a.P.evalSpec.pair_error (a.low_fine j) (a.calm j) (a.calm j)
  simp only [pairing_self, inputs, a.norm_x] at h
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 2)
  unfold signal
  have small : p.err + Panel.evalConst * p.η * 1 * 1 ≤ 1 := by
    tropical unfold [Panel.evalConst] [p.large]
  linarith only [(abs_le.mp h).2, (abs_le.mp (a.bulk (a.low_fine j))).2, small]

theorem x_norm (j) : dist (a.x j) 0 ≤ 2 :=
  (shade_norm p.bp.le _).trans (a.signal_norm j)

omit [Panel.BookAPI] in
theorem shade_signal (j) : dist (a.signal j) (a.x j) ≤ p.e 10 :=
  (shade_small p.bp (a.P.evalSpec.thin (a.low_fine j) (a.calm j))).trans (by tropical [p.large])

omit [Panel.BookAPI] in
theorem shade_trial (hz : a.P.amp z ≤ p.R^3) :
    dist (a.P.book a.X z) (a.trial z) ≤ p.e 5 :=
  (shade_small p.bp (Paints.const (a.low_fine 0) hz).thin).trans (by tropical [p.large])

def big := a.w.u.scale (p.R^3)

omit [Panel.BookAPI] [Panel.EvalAPI] in
theorem big_amp : a.P.amp a.big ≤ p.R^3 := by
  have hp := (pow_pos p.pos 3).le
  rw [big, a.P.amp_scale _ hp]
  exact mul_le_of_le_one_right hp a.amp_u

omit [Panel.EvalAPI] in
theorem norm_big : dist (a.trial a.big) 0 ≤ p.R^3 :=
  (shade_norm p.bp.le _).trans (a.base_norm.le.trans a.big_amp)

private theorem pair_trial (hz : a.P.amp z ≤ p.R^3)
    {k : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1)
    (h : ∀ Z l, pairing (a.P.book Z (a.w.x l)) (a.P.book Z z) = k * len a.C Z)
    (j) :
    k - p.e 3 ≤ pairing (a.trial z) (a.x j) := by
  have calm : a.P.Calm (fun _ : (a.pkt.low j).idx => z) (p.R^3) :=
    ⟨(pow_pos p.pos _).le, fun _ => hz⟩
  let v := a.P.eval (a.pkt.low j).lay (fun _ => z)
  have e1 : k - pairing (a.signal j) v ≤ p.e 5 := by
    have h' := a.P.evalSpec.pair_error (a.low_fine j) (a.calm j) calm
    simp only [inputs, h, ← Finset.mul_sum] at h'
    have f := (abs_le.mp (a.bulk (a.low_fine j))).1
    have : k * p.err + Panel.evalConst * p.η * 1 * p.R ^ 3 ≤ p.e 5 := by
      tropical unfold [Panel.evalConst] [p.large, k1, k0]
    unfold signal
    linear_combination (abs_le.mp h').1 + k * f + this
  have e2 : pairing v (a.signal j) - pairing (a.trial z) (a.signal j) ≤ p.e 4 := by
    refine (abs_le.mp (abs_pairing_sub_le ..)).2.trans ?_
    have d : dist v (a.trial z) ≤ Panel.evalConst * p.η * p.R^3 + p.e 5 :=
      (dist_triangle ..).trans (add_le_add (Paints.const (a.low_fine j) hz).close (a.shade_trial hz))
    exact (mul_le_mul d (a.signal_norm j) dist_nonneg (dist_nonneg.trans d)).trans
      (by tropical unfold [Panel.evalConst] [p.large])
  have e3 : pairing (a.signal j) (a.trial z) - pairing (a.x j) (a.trial z) ≤ p.e 4 := by
    have d : dist (a.trial z) 0 ≤ p.R^3 :=
      (shade_norm p.bp.le _).trans (a.base_norm.le.trans hz)
    exact (abs_le.mp (abs_pairing_sub_le ..)).2.trans
      ((mul_le_mul (a.shade_signal j) d dist_nonneg (p.pos_e _).le).trans (by tropical [p.large]))
  rw [pairing_comm (a.signal _) v] at e1
  rw [pairing_comm (a.trial _) (a.signal _)] at e2
  rw [pairing_comm]
  linarith only [e1, e2, e3, show p.e 5 + p.e 4 + p.e 4 ≤ p.e 3 by tropical [p.large]]

theorem gain (j) : p.g - p.e 3 ≤ pairing (a.trial a.w.v) (a.x j) :=
  a.pair_trial (a.amp_v.trans (by tropical [p.large])) p.gp.le p.unit
    (fun Z => (a.checks Z).gain) j

theorem angle (j) : 0 - p.e 3 ≤ pairing (a.trial a.big) (a.x j) := by
  refine a.pair_trial a.big_amp le_rfl (by norm_num) (fun Z l => ?_) j
  have hp := (pow_pos p.pos 3).le
  rw [big, Book.map_scale _ _ hp, pairing_dilate_right _ _ hp, (a.checks Z).angle, mul_zero, zero_mul]

omit [Panel.BookAPI] in
/-- Testing with the large trial suffices for the sign bound. -/
theorem sign {c : a.F} (hc : dist c 0 ≤ 4) (h : -100 ≤ pairing (a.trial a.big) c) :
    -p.e 2 ≤ pairing c (a.trial a.w.u) := by
  have d (y : BookPoint a.Ω) (hy : a.P.amp y ≤ p.R^3) :
      |pairing (a.P.book a.X y) c - pairing (a.trial y) c| ≤ p.e 4 :=
    (abs_pairing_sub_le ..).trans
      ((mul_le_mul (a.shade_trial hy) hc dist_nonneg (p.pos_e _).le).trans (by tropical [p.large]))
  have hp := (pow_pos p.pos 3).le
  have d₁ := (abs_le.mp (d _ a.big_amp)).1
  rw [big, Book.map_scale _ _ hp, pairing_dilate _ _ hp] at d₁
  have d₂ := (abs_le.mp (d _ (a.amp_u.trans (by tropical [p.large])))).2
  rw [pairing_comm]
  apply le_of_mul_le_mul_left _ (pow_pos p.pos 3)
  unfold big at h
  have : 100 + p.e 4 + p.R^3 * p.e 4 ≤ p.R^3 * p.e 2 := by tropical [p.large]
  linear_combination h + d₁ + p.R^3 * d₂ + this

end Arena
end

/-! # Posting input flags along the edges -/

section
open Real WeightMonodromy.LT.Corner
open scoped Ac

namespace Arena
variable {p : Scale} (a : Arena p)

/-- Clipped edge plans. -/
def ink (j i : Fin p.N) (f) := shade p.b (a.P.mix (a.pkt.edge j i).split f)
def lowInk (j i) := a.ink j i (a.inputs j ∘ Prod.fst)
def auxInk (j i) := a.ink j i (fun _ => a.w.u)

private theorem price {A : ℝ} (h : A ≤ p.R^3) :
    paintErr p.b p.η A ≤ p.e 1000 := by
  unfold paintErr
  tropical unfold [Panel.evalConst] [h, p.large]

variable [Panel.EvalAPI]

theorem cost_trial (j) {z} (hz : a.P.amp z ≤ p.R^3) :
    cost p.b (a.lo j) (a.trial z) ≤ p.e 1000 :=
  (((Paints.const (a.low_fine j) hz).rep a.mirrors p.bp.le).bound).trans (price le_rfl)

theorem postLow (j i) :
    Matches p.b (a.edge j i) (a.x j) (a.lowInk j i) (p.e 1000) :=
  ((Paints.refines (a.edge_fine j i) (a.low_fine j) (a.pkt.left j i)
      (a.calm j)).rep a.mirrors p.bp.le).mono
    (price (by tropical [p.large]))

theorem postAux (j i) :
    Matches p.b (a.edge j i) (a.trial a.w.u) (a.auxInk j i) (p.e 1000) :=
  ((Paints.const (a.edge_fine j i) a.amp_u).rep a.mirrors p.bp.le).mono
    (price (by tropical [p.large]))

end Arena
end
