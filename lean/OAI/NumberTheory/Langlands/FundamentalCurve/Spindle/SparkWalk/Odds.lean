module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Card
import Mathlib.Tactic.LinearCombination

/-!
# Walk ledger algebra

Average, tower and conditional cross-moment calculations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SparkWalk

open Filter Topology

variable {B : Bank} {C D : Card}

variable {d : C.Ω → Card}

/-- Carryable on some equipment box. -/
def Holds (B : Bank) (C : Card) := ∃ X ∈ B, C ∈ X

lemma Holds.legal (h : OpenBank B) (hs : Holds B C) : C.Legal := by
  obtain ⟨X, hX, hC⟩ := hs
  exact h.legal X hX C hC

lemma Holds.scale (h : OpenBank B) (hs : Holds B C) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Holds B (C.scale a b) := by
  obtain ⟨X, hX, hC⟩ := hs
  obtain ⟨_, hY, hC'⟩ := h.scale X hX a b ha hb
  exact ⟨_, hY, hC' _ hC⟩

lemma Holds.tree (h : OpenBank B) (hs : Holds B C)
    {Y} (hY : Y ∈ B) (hd : ∀ i, d i ∈ Y) : Holds B (C.tree d) := by
  obtain ⟨X, hX, hC⟩ := hs
  obtain ⟨_, hZ, hC'⟩ := h.tree X hX Y hY
  exact ⟨_, hZ, hC' _ hC _ hd⟩

lemma avg_const (h : C.Legal) (x : ℝ) : C.avg (fun _ => x) = x := by
  rw [Card.avg, ← Finset.sum_mul, h.mass, one_mul]

lemma avg_add {f g : C.Ω → ℝ} :
    C.avg (fun i => f i + g i) = C.avg f + C.avg g := by
  simp [Card.avg, mul_add, Finset.sum_add_distrib]

lemma avg_mul (x : ℝ) (f : C.Ω → ℝ) :
    C.avg (fun i => x * f i) = x * C.avg f := by
  rw [Card.avg, Card.avg, Finset.mul_sum]; simp_rw [mul_left_comm x]

lemma avg_mul' (x : ℝ) (f : C.Ω → ℝ) :
    C.avg (fun i => f i * x) = C.avg f * x := by
  simpa only [mul_comm x] using avg_mul x f

lemma avg_congr {f g : C.Ω → ℝ} (h : ∀ i, f i = g i) : C.avg f = C.avg g := by rw [funext h]

lemma avg_mono (h : C.Legal) {f g : C.Ω → ℝ} (hf : ∀ i, f i ≤ g i) :
    C.avg f ≤ C.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (h.nn i)

lemma avg_le (h : C.Legal) {f : C.Ω → ℝ} {x : ℝ} (hf : ∀ i, f i ≤ x) :
    C.avg f ≤ x :=
  (avg_mono h (g := fun _ => x) hf).trans_eq (avg_const h x)

abbrev tip (i : C.Ω) (j : (d i).Ω) : (C.tree d).Ω := toLex ⟨i, j⟩

lemma tip_induct {p : (C.tree d).Ω → Prop} (h : ∀ i j, p (tip i j)) : ∀ z, p z :=
  fun z => h (ofLex z).1 (ofLex z).2

lemma tower (f : (C.tree d).Ω → ℝ) :
    (C.tree d).avg f = C.avg fun i => (d i).avg fun j => f (tip i j) := by
  let e : ((i : C.Ω) × (d i).Ω) ≃ (C.tree d).Ω := toLex
  unfold Card.avg
  rw [← e.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => mul_assoc ..

lemma avg_cross (h : C.Legal) {f g : C.Ω → ℝ} (x y : ℝ)
    (hf : C.avg f = 0) (hg : C.avg g = 0) :
    C.avg (fun i => (x + f i)*(y + g i)) = x*y + C.avg (fun i => f i * g i) := by
  simp only [mul_add, add_mul, avg_add]
  rw [avg_const h, avg_mul, avg_mul', hf, hg]; ring

lemma avg_sq (h : C.Legal) {f : C.Ω → ℝ} (x : ℝ) (hf : C.avg f = 0) :
    C.avg (fun i => (x + f i)^2) = x^2 + C.avg (fun i => f i ^ 2) := by
  simpa only [sq] using avg_cross h x x hf hf

lemma diag_add (p q : Triple) (x : Plane) : diag (p+q) x = diag p x + diag q x := by
  simp [diag, form]; ring

lemma diag_smul (a : ℝ) (p : Triple) (x : Plane) : diag (a • p) x = a * diag p x := by
  simp [diag, form]; ring

lemma diag_zero (x : Plane) : diag 0 x = 0 := by simp [diag, form]

lemma avg_diag {f : C.Ω → Triple} (hf : ∀ j, C.avg (fun i => f i j) = 0) (x : Plane) :
    C.avg (fun i => diag (f i) x) = 0 := by
  simp only [diag, form, avg_add, avg_mul', hf, zero_mul, add_zero]

lemma cross_tree (hd : ∀ i, (d i).Legal) (x y : Plane) :
    (C.tree d).cross x y = C.cross x y + C.avg fun i => (d i).cross x y := by
  unfold Card.cross
  rw [tower, ← avg_add]
  refine avg_congr fun i => ?_
  change (d i).avg (fun j => diag (C.g i + (d i).g j) x * diag (C.t i + (d i).t j) y) = _
  simp_rw [diag_add]
  exact avg_cross (hd i) _ _ (avg_diag (hd i).g x) (avg_diag (hd i).t y)

lemma dt_tree (hd : ∀ i, (d i).Legal) :
    (C.tree d).dt = C.dt + C.avg fun i => (d i).dt := by
  unfold Card.dt
  rw [tower, ← avg_add]
  refine avg_congr fun i => ?_
  change (d i).avg (fun j => det (C.t i + (d i).t j)) = _
  have key (a b : ℝ) (k l) := avg_cross (hd i) a b ((hd i).t k) ((hd i).t l)
  simp only [det, add_mul, avg_add]
  simp only [Pi.add_apply, key]; ring

lemma g2_tree (hd : ∀ i, (d i).Legal) (j) :
    (C.tree d).gpow j 2 = C.gpow j 2 + C.avg fun i => (d i).gpow j 2 := by
  unfold Card.gpow
  rw [tower, ← avg_add]
  exact avg_congr fun i => avg_sq (hd i) (C.g i j) ((hd i).g j)

lemma t2_tree (hd : ∀ i, (d i).Legal) (j) :
    (C.tree d).tpow j 2 = C.tpow j 2 + C.avg fun i => (d i).tpow j 2 := by
  unfold Card.tpow
  rw [tower, ← avg_add]
  exact avg_congr fun i => avg_sq (hd i) (C.t i j) ((hd i).t j)

lemma dt_scale (C : Card) (a b : ℝ) :
    (C.scale a b).dt = b^2 * C.dt := by
  change C.avg (fun i => det (b • C.t i)) = _
  rw [Card.dt, ← avg_mul]
  exact avg_congr fun i => by simp [det]; ring

lemma cross_scale (C : Card) (a b : ℝ) (x y : Plane) :
    (C.scale a b).cross x y = (a*b) * C.cross x y := by
  change C.avg (fun i => diag (a • C.g i) x * diag (b • C.t i) y) = _
  rw [Card.cross, ← avg_mul]
  exact avg_congr fun i => by rw [diag_smul, diag_smul]; ring

lemma gpow_scale (C : Card) (a b : ℝ) (j) (n) :
    (C.scale a b).gpow j n = a^n * C.gpow j n := by
  change C.avg (fun i => (a * C.g i j)^n) = _
  simp_rw [mul_pow]; exact avg_mul ..

lemma tpow_scale (C : Card) (a b : ℝ) (j) (n) :
    (C.scale a b).tpow j n = b^n * C.tpow j n := by
  change C.avg (fun i => (b * C.t i j)^n) = _
  simp_rw [mul_pow]; exact avg_mul ..

lemma back_scale (h : C.Back) (a b : ℝ) : (C.scale a b).Back := by
  constructor <;> simp [Card.scale, h.t, h.e, h.v, h.w]
  rfl

lemma back_add (hc : C.Back) (hd : D.Back) (h : C.Legal) : (C.tree fun _ => D).Back := by
  constructor <;> simp [Card.tree, hc.t, hd.t, hc.e, hd.e, hc.v, hd.v, hc.w, hd.w, avg_const h] <;> rfl

/-- Proportional ledger. -/
structure Like (C : Card) (p : ℝ) (E : Card) : Prop where
  e (x y) : C.e x y = p * E.e x y
  v (x) : C.v x = p * E.v x
  w (x) : C.w x = p * E.w x
  cross (x y) : C.cross x y = p * E.cross x y
  dt : C.dt = p * E.dt

lemma Like.scale (C : Card) (a : ℝ) : Like (C.scale a a) (a^2) C where
  e _ _ := rfl
  v _ := rfl
  w _ := rfl
  cross x y := by rw [cross_scale, sq]
  dt := dt_scale ..

lemma Like.back (h : C.Back) (hL : C.Legal) (E : Card) : Like C 0 E := by
  constructor <;> simp [Card.cross, Card.dt, h.t, diag_zero, h.v, h.w, h.e,
    det, avg_const hL]

lemma Like.tree {p E} (h : Like C p E) (hd : ∀ i, (d i).Legal)
    {q : C.Ω → ℝ} (he : ∀ i, Like (d i) (q i) E) :
    Like (C.tree d) (p + C.avg q) E where
  e x y := by simp only [Card.tree, h.e, (he _).e, avg_mul', add_mul]
  v x := by simp only [Card.tree, h.v, (he _).v, avg_mul', add_mul]
  w x := by simp only [Card.tree, h.w, (he _).w, avg_mul', add_mul]
  cross x y := by simp only [cross_tree hd, h.cross, (he _).cross, avg_mul', add_mul]
  dt := by simp only [dt_tree hd, h.dt, (he _).dt, avg_mul', add_mul]
