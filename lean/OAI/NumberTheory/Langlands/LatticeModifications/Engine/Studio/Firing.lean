module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Studio.Dials
import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Clear.Slab

/-!
# Meter fires in windows

For both full and early phases, read bills as score plus losses.
The expansion works also for small perturbations of a glow point.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

open Real MeterTree Rates

variable {g : Bounds} {pair run : Bool} {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℝ}
namespace Studio

variable (S : Studio g pair run ι u)
local notation "T" => g.tree pair run

open Digit FieldSetup Finset

def tariff (r : S.v.Records) (i : S.v.Cell) : (T).Tariff :=
  ⟨(r i).read, (r i).loss, S.v.rank i, (r i).normalLoss⟩

def target (i : S.v.Cell) : (T).Tariff :=
  ⟨S.v.goal i, 0, S.v.rank i, 0⟩

def lines (L : ℕ) (D : (T).Dial) (F : S.v.Cell → (T).Tariff) :=
  ∑ i, (S.v.slab i).length * score D L (F i)

def excise (L : ℕ) (r : S.v.Records) :=
  ∑ i, (S.v.slab i).mass * cost g.q L (S.tariff r i)

/-- Slate reading, always at full tree depth. -/
def reading (D : (T).Dial) := S.lines (T).N D S.target

/-- Window estimates needed by a stamp. -/
structure Stamp (L : ℕ) (t : ℝ) (X : Lane pair → Traj g.p ι) (r : S.v.Records) : Prop where
  scenes : S.v.Scenes g.D L S.z.root X t r
  unary (h : pair = false) (i) : (r i).normalLoss = 0
  normal (i) :
    0 ≤ (r i).normalLoss ∧ exp (S.v.slab i).stop * (r i).normalLoss ≤ t * S.v.G
  edge (h : 0 < L) (i l w j) :
    0 ≤ (r i).loss l w j ∧ exp (S.v.slab i).stop * (r i).loss l w j ≤ (t * S.v.T) / 10

variable {S} {X : Lane pair → Traj g.p ι} {L : ℕ} {t : ℝ} {r : S.v.Records}
  {D : (g.tree pair run).Dial} {y : (g.tree pair run).Row → Sheet g.p ι}

lemma stamp_quote (h : S.v.Quote g.D g.K g.R run X t r) : S.Stamp (T).N t X r := by
  have hL : (T).N ≤ if run then ⌊g.R⌋₊ else 0 := by
    dsimp only [Bounds.tree]; split
    · exact Nat.le_floor g.span
    · exact le_rfl
  refine ⟨fun i => (h.scenes i).shorter S.z.root_le hL,
    fun hp i => (h.audit i).unary hp, fun i => (h.audit i).normal, ?_⟩
  intro hN i
  exact (h.audit i).loss (by cases run; simp at hN; rfl)

lemma stamp_tip (l : S.z.lit = true) (h : S.v.Tip g.D g.K g.s X r) :
    S.Stamp 1 (cap g.s^2) X r := by
  refine ⟨fun i => (h.scenes i).shorter (S.z.lit_ok l).2.2 le_rfl,
    fun _ => h.normal, ?_, fun _ => h.loss⟩
  intro i
  rw [h.normal, mul_zero]
  exact ⟨le_rfl, mul_nonneg (by positivity) S.hv.range.1⟩

private lemma Canvas.scene
    (c : S.Canvas X y) (h : S.Stamp L t X r)
    {v : ℝ} (hv : v ∈ slit g.p) {i m} (hi : (S.v.slab i).Hit g.p m (v+S.z.root)) :
    Scene g.D L m (fun _ => S.v.shear) (S.tariff r i) (fun j => (y j).T.M v)
      (fun x => t*(S.v.G + S.margin) * S.breeze ((T).level x) * exp (-v))
      (fun x => t*S.margin * S.breeze ((T).level x) * exp (-v)) := by
  have sector := h.scenes i _ ⟨hv.1.trans_le (le_add_of_nonneg_right S.z.inRange.1),
    add_le_of_nonpos_left hv.2⟩ _ hi
  rw [S.control_margin, ←mul_add] at sector
  obtain ⟨Y, ht, hl, hp⟩ := sector
  have value (x) (l : (T).Lane) :
      (y (x, l)).T.M v = (X l).M (v+S.z.root + (T).level x * log g.q) := by
    rw [c.trajectory, add_assoc]; rfl
  have eq (a : ℝ) (n : ℕ) :
      a * S.breeze n * exp (-v) = a * (exp (-(v+S.z.root)) * g.q⁻¹ ^ n) := by
    rw [breeze, neg_add, exp_add]
    ring
  refine ⟨fun h0 => ⟨(S.hv.unary h0).2 i, h.unary h0 i⟩, Y, ht, ?_, ?_⟩
  · intro h0 x hx
    beta_reduce
    rw [eq, value]; exact hl h0 _ hx _
  · intro h0 x hx
    beta_reduce
    rw [eq, eq, value, value]; exact hp h0 _ hx

private lemma cooled {w : Slab} {v : ℝ} {m} (hi : w.Hit g.p m (v+S.z.root))
    {x a : ℝ} (hx : 0 ≤ x ∧ exp w.stop * x ≤ a) (n : ℕ) :
    exp v * phase g.p g.D m n * x ≤ a * S.breeze n := by
  have h : 0 < (g.p.val:ℝ) := by exact_mod_cast g.p.prop.pos
  have e : phase g.p g.D m n = (g.p.val:ℝ)^m * g.q⁻¹ ^ n := by
    rw [phase, zpow_sub₀ h.ne', div_eq_mul_inv, mul_comm (n:ℤ), zpow_mul,
      zpow_natCast, zpow_natCast, inv_pow]
    rfl
  have b := (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hi.2) hx.1).trans hx.2
  apply le_trans _ (mul_le_mul_of_nonneg_right b (S.breeze_pos n).le)
  rw [e, breeze, exp_add, exp_add, mul_comm _ (logP _), exp_mul, exp_logP, rpow_intCast, exp_neg]
  exact le_of_eq (by field_simp)

private lemma Canvas.fires (c : S.Canvas X y) (h : S.Stamp L t X r) (f : S.Flame L t D)
    {v : ℝ} (hv : v ∈ slit g.p) {i m} (hi : (S.v.slab i).Hit g.p m (v+S.z.root)) :
    Fires g.D L y (fun _ => S.v.shear) D (S.reserve t) v m (S.tariff r i) where
  scene := by
    refine (c.scene h hv hi).mono le_rfl (fun _ x _ =>
      mul_le_mul_of_nonneg_right (f.buffer x).2 (by positivity)) ?_
    intro x _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (S.buffer_need f.pos.le x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [S.margin_pos]) f.pos.le) (by positivity))
  edge e he := by
    refine (cooled hi (h.edge (by omega) i e.lane e.path e.slot) _).trans ?_
    dsimp only [reserve, amp]
    rw [div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (mul_nonneg S.T_pos.le (by positivity)) (S.rise _).1)
      f.pos.le) (by positivity)
  pair _ x _ := (add_le_add le_rfl (cooled hi (h.normal i) _)).trans (f.buffer x).1

/-- Phase bill identity. -/
lemma Canvas.bill [GeoAPI] (c : S.Canvas X y) (h : S.Stamp L t X r) (f : S.Flame L t D) :
    Sheet.bill y (S.coil.top L).mat (mask L (temp D)) =
      S.lines L D (S.tariff r) + exp (-S.z.root) * S.excise L r := by
  apply Eq.trans (c.clear.bill f.allowed S.hv.cover S.z.root (S.tariff r)
    (fun _ hv _ _ hi => c.fires h f hv hi))
  rw [sum_add_distrib, lines, excise, mul_sum]
  simp_rw [← mul_assoc]
  rfl

variable (S)

lemma lines_add (L) (D E) (F) :
    S.lines L (D+E) F = S.lines L D F + S.lines L E F := by
  simp only [lines, score_add, mul_add, sum_add_distrib]

lemma lines_smul (L) (a : ℝ) (D) (F) :
    S.lines L (a • D) F = a * S.lines L D F := by
  simp only [lines, score_smul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

lemma reading_zero : S.reading 0 = 0 := by
  simpa [reading] using S.lines_smul (T).N 0 0 S.target

variable {S}

lemma lines_exact (hex : S.v.Exact run r) (D) :
    S.lines (T).N D (S.tariff r) = S.reading D := by
  refine sum_congr rfl fun i _ => ?_
  simp only [score, tariff, target]
  by_cases hr : run = true
  · rw [show (r i).read = S.v.goal i from congrFun (hex hr) i]
  · simp [record, ite_eq_right hr]

variable [GeoAPI]

lemma Canvas.full_bill (c : S.Canvas X y)
    (h : S.v.Quote g.D g.K g.R run X t r) (f : S.Flame (T).N t D) :
    Sheet.bill y S.coil.mat (temp D) =
      S.lines (T).N D (S.tariff r) + exp (-S.z.root) * S.excise (T).N r := by
  have e := c.bill (stamp_quote h) f
  rwa [Coil.top_full, mask_full] at e

lemma Canvas.secant (c : S.Canvas X y)
    (h : S.v.Quote g.D g.K g.R run X 1 r) (hex : S.v.Exact run r)
    (hd : D = S.base ∨ D = S.tint ∨ D = 0)
    {a : ℝ} (ha : |a| ≤ (cap g.s)⁻¹) :
    0 ≤ temp S.base + a • temp D ∧
      Sheet.bill y S.coil.mat (temp S.base + a • temp D) =
        Sheet.bill y S.coil.mat (temp S.base) + a * S.reading D := by
  rw [← temp_smul, ← temp_add]
  have f := S.flame_test hd ha
  refine ⟨fun i => f.fits.warm.temp_nonneg i (level_le _), ?_⟩
  rw [c.full_bill h f, c.full_bill h S.flame_base, lines_add, lines_smul, lines_exact hex D]
  exact add_right_comm ..

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Engine

