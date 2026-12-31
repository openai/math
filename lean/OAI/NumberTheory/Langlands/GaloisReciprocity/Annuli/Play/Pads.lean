module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play.Track
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Ticket

/-!
# Tile grading
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands Digit EN Lab Real MeasureTheory _root_.Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play

variable {p n b M : ℕ} {I : Type}

/-- Coordinates within each tile ordered in each column. -/
structure Tiled (p b : ℕ) (x : Track I n) : Prop where
  reg : Regular p x
  ord : ∀ u ∈ slit p, ∀ i, ∀ j k : Fin n, j ≤ k → j.val / b = k.val / b →
    x i k u ≤ x i j u

/-- Last tile split. -/
lemma endCut (b M : ℕ) : Cut (b * (M + 1)) (b * M) b := ⟨rfl⟩

lemma Good.tiled {x : Track I n} (h : Good p x) : Tiled p b x :=
  ⟨h.reg, fun u hu i _ _ l _ => h.ord u hu i l⟩

namespace Tiled

lemma zero : Tiled p b (0 : Track I n) := Good.zero.tiled

lemma add {x y : Track I n} (h : Tiled p b x) (k : Tiled p b y) :
    Tiled p b (x + y) :=
  ⟨h.reg.add k.reg, fun u hu i j l le e =>
    add_le_add (h.ord u hu i j l le e) (k.ord u hu i j l le e)⟩

variable {x : Track I (b * (M + 1))}

lemma first (h : Tiled p b x) : Tiled p b (x.slice (endCut b M).first) :=
  ⟨fun _ _ => h.reg _ _, fun u hu i _ _ l e => h.ord u hu i _ _ l e⟩

lemma tile_last (j : Fin b) : ((endCut b M).last j).val / b = M := by
  change (b * M + j.val) / b = M
  rw [Nat.mul_add_div (Nat.pos_of_ne_zero (show b ≠ 0 by have := j.isLt; omega)), Nat.div_eq_of_lt j.isLt, Nat.add_zero]

lemma last (h : Tiled p b x) : Good p (x.slice (endCut b M).last) :=
  ⟨fun _ _ => h.reg _ _, fun u hu i _ _ l =>
    h.ord u hu i _ _ ((endCut b M).last_strict.monotone l)
      (by rw [tile_last, tile_last])⟩

end Tiled

def attach (M : ℕ) (A : Type) [Finite A] [Nonempty A] :
    Gate ((ofFinite A).prod (ofFinite (Fin M → A))) (ofFinite (Fin (M + 1) → A)) :=
  gate (Fin.consEquiv (fun _ => A))

abbrev Wire (p : ℕ) [Fact p.Prime] (I : Type) [Finite I] (b : ℕ)
    (A : Type) [Finite A] [Nonempty A] :=
  Gate (ofFinite (Vec p b I)) (ofFinite A)

namespace Player

variable [Fact p.Prime] [Fintype I]
variable {G : Geo finiteKit} (m : Player p G)
variable {A : Type} [Finite A] [Nonempty A]
variable (w : Wire p I b A) (B : Dress p I)

/-- Array of grade states. -/
def pads : {M : ℕ} → Track I (b * M) → St G (Fin M → A)
  | 0, _ => 0
  | M + 1, x =>
    let h := endCut b M
    push (attach M A) (push w (m.run B (x.slice h.last)) ⊗ₑ pads (x.slice h.first))

lemma pads_zero : m.pads w B (0 : Track I (b * M)) = 0 := by
  induction M with
  | zero => rfl
  | succ M ih => rw [pads, Track.slice_zero, Track.slice_zero, ih, run_zero, push_zero, zero_tens_zero, push_zero]

lemma pads_congr (C : Dress p I) (e : B.act b = C.act b) (x : Track I (b * M)) :
    m.pads w B x = m.pads w C x := by
  induction M with
  | zero => rfl
  | succ M ih => rw [pads, pads, ih, run, run, e]

variable [API]

lemma pads_together (C : Dress p I) {x : Track I (b * M)}
    (h : Tiled p b x) (hx : Together x) : m.pads w B x = m.pads w C x := by
  induction M with
  | zero => rfl
  | succ M ih =>
    obtain ⟨v, rfl⟩ := hx
    rw [pads, pads, ih h.first ⟨_, rfl⟩, run_together _ _ h.last.reg ⟨_, rfl⟩, run_together _ _ h.last.reg ⟨_, rfl⟩]

lemma dist_pads {x y : Track I (b * M)} (h : Tiled p b x) (k : Tiled p b y) :
    dist (m.pads w B x) (m.pads w B y) ^ 2 = m.w * energy p (x - y) := by
  induction M with
  | zero =>
    have he : energy p (x - y) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun j => Fin.elim0 j
    rw [pads, pads, dist_self, he, mul_zero]; norm_num
  | succ M ih =>
    rw [pads, pads, dist_push, dist_tens_sq, dist_push, dist_run _ _ h.last k.last, ih h.first k.first,
      energy_cut (x - y) (endCut b M), mul_add m.w, add_comm]
    rfl

end Player

/-- Heat direction constant within tiles, strictly dropping across tiles. -/
def wind (b : ℕ) : Track I n := fun _ j _ => -(↑(j.val / b))

lemma wind_good : Good p (wind b : Track I n) :=
  ⟨fun _ _ => OK.const _, fun _ _ _ _ _ h =>
    neg_le_neg (Nat.cast_le.mpr (Nat.div_le_div_right h))⟩

lemma wind_tiled (t : ℝ) : Tiled p b (t • wind b : Track I n) := by
  refine ⟨wind_good.reg.smul t, ?_⟩
  intro u _ i j k _ e
  simp [wind, e]

/-! A gate into tiles that works at high heat for all ordered inputs and dressings. -/
namespace Player

variable [Fact p.Prime] [Fintype I]
variable {G : Geo finiteKit} (m : Player p G)
variable {A : Type} [Finite A] [Nonempty A]
variable (w : Wire p I b A) (B : Dress p I)

def Aligns (e : Wire p I (b * M) (Fin M → A)) : Prop :=
  ∀ (C : Dress p I) (x : Track I (b * M)), Good p x →
    ∀ᶠ t : ℝ in atTop,
      push e (m.run C (x + t • wind b)) = m.pads w C (x + t • wind b)

variable [API]

theorem aligns (M : ℕ) : ∃ e : Wire p I (b * M) (Fin M → A), m.Aligns w e := by
  induction M with
  | zero =>
    have : Unique (C p (b * 0)) := by rw [C, Nat.mul_zero, pow_zero]; infer_instance
    refine ⟨gate ⟨fun _ j => Fin.elim0 j, fun _ _ => 0, fun _ => Subsingleton.elim .., fun _ => Subsingleton.elim ..⟩, fun C x _ => ?_⟩
    filter_upwards with t
    have e : x + t • wind b = 0 := funext fun _ => funext (fun j => Fin.elim0 j)
    rw [e, pads, run_zero, push_zero]
  | succ M ih =>
    obtain ⟨e, he⟩ := ih
    let h := endCut b M
    obtain ⟨s⟩ := Section.exists_section (h.ins_inj p I) (h.exact p I) (h.head_surj p I)
    refine ⟨(s.split.trans (w.prod e)).trans (attach M A), fun C x hx => ?_⟩
    obtain ⟨d, hd⟩ := hx.reg.bounded
    filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop (2 * d),
      he C _ (hx.slice h.first_strict.monotone)] with t ht hk ee
    rw [pads, push_trans, push_trans,
      m.run_split _ h s (d - t * M) (hx.add (wind_good.smul ht)), push_prod]
    · apply congrArg (push _)
      refine congrArg₂ tens rfl ?_
      exact ee
    · intro u hu i j
      change x i (h.last j) u + t * -(↑((h.last j).val / b : ℕ)) ≤ _
      rw [Tiled.tile_last]
      linarith [(abs_le.mp (hd i (h.last j) u hu)).2]
    · intro u hu i j
      change _ ≤ x i (h.first j) u + t * -(↑(j.val / b : ℕ))
      have q : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at j; exact Fin.elim0 j)
      have jj : (↑(j.val / b : ℕ) : ℝ) + 1 ≤ M := by
        exact_mod_cast (show j.val / b + 1 ≤ M from (Nat.div_lt_iff_lt_mul q).mpr
          (by rw [mul_comm M]; exact j.isLt))
      linarith [mul_le_mul_of_nonneg_left jj ht, (abs_le.mp (hd i (h.first j) u hu)).1]

end Player

namespace Course

/-- Extend parallel tracks with common direction. -/
lemma toward {X J : Type} [MetricSpace X] [CAT0 X] [Finite J]
    {c d : ℝ} (r : ℝ → Prop) (g : J → ℝ → X) (v : ℝ → X) (w : ℝ) (k : J → ℝ)
    (along : ∀ t : ℝ, t ≥ 0 → r (c + t * (d - c)))
    (metric : ∀ j s t, r s → r t → dist (g j s) (g j t) ^ 2 = (s - t) ^ 2 * w)
    (near : ∀ j s, r s → dist (g j s) (v s) ^ 2 = k j) :
    Toward (fun j => g j c) (fun j => g j d) := by
  have hc : r c := by simpa using along 0 le_rfl
  have hd : r d := by simpa using along 1 zero_le_one
  obtain ⟨C, hC⟩ := (Set.finite_range (fun j => √(k j))).bddAbove
  refine ⟨C + C, fun t ht => ?_⟩
  let a := c + t⁻¹ * (d - c)
  have ha : r a := along _ (inv_nonneg.mpr ht.1.le)
  have bound j : dist (g j a) (v a) ≤ C := by
    rw [←sqrt_sq dist_nonneg, near _ _ ha]
    exact hC (Set.mem_range_self j)
  refine ⟨fun j => g j a, fun i j =>
    (dist_triangle_right _ _ _).trans (add_le_add (bound i) (bound j)), fun j => ?_⟩
  have h := dist_interp_sq_le (g j c) (g j a) (g j d) ht.1.le ht.2
  rw [metric _ _ _ hc hd, metric _ _ _ ha hd, metric _ _ _ hc ha] at h
  refine dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (h.trans_eq ?_) (sq_nonneg _)))
  have e : d = c + t * (a - c) := by dsimp [a]; field_simp [ht.1.ne']; ring
  rw [e]
  ring

end Course

namespace Player

variable [Fact p.Prime] [Fintype I]
variable {G : Geo finiteKit} (m : Player p G)
variable {A : Type} [Finite A] [Nonempty A]
variable (w : Wire p I b A) (B : Dress p I)
variable [API]

/-- Grading from any finite family, e.g. containing also the zero reference. -/
theorem grades {e : Wire p I (b * M) (Fin M → A)} (h : m.Aligns w e)
    {J : Type} [Finite J] (D : J → Dress p I) (x : J → Track I (b * M))
    (hx : ∀ j, Good p (x j)) :
    ∃ y, Toward (fun j => push e (m.run (D j) (x j))) y ∧
      Toward y (fun j => m.pads w (D j) (x j)) := by
  obtain ⟨t, ht, E⟩ := ((eventually_ge_atTop 0).and
    (eventually_all.mpr (fun j => h (D j) _ (hx j)))).exists
  let z (s : ℝ) : Track I (b * M) := s • wind b
  have tg s : Together (z s) := ⟨fun j _ => s * -(↑(j.val / b : ℕ)), rfl⟩
  have good j s (hs : 0 ≤ s) : Good p (x j + z s) := (hx j).add (wind_good.smul hs)
  have tiled j s : Tiled p b (x j + z s) := (hx j).tiled.add (wind_tiled s)
  let w₀ := m.w * energy p (wind b : Track I (b * M))
  let k j := m.w * energy p (x j)
  have metric j (u v : ℝ) : m.w * energy p ((x j + z u) - (x j + z v)) = (u - v) ^ 2 * w₀ := by
    unfold z w₀
    rw [add_sub_add_left_eq_sub, ←sub_smul, energy_smul, mul_left_comm]
  have zz j : x j + z 0 = x j := by simp [z]
  suffices ∃ y, Toward (fun j => push e (m.run (D j) (x j + z 0))) y ∧
    Toward y (fun j => m.pads w (D j) (x j + z 0)) by simpa only [zz] using this
  refine ⟨fun j => push e (m.run (D j) (x j + z t)), ?_, ?_⟩
  · refine Course.toward (0 ≤ ·) (fun j s => push e (m.run (D j) (x j + z s)))
      (fun s => push e (m.play (sheet p (z s)))) w₀ k ?_ ?_ ?_
    · intro s hs; simpa using mul_nonneg hs ht
    · intro j u v hu hv
      rw [dist_push, dist_run _ _ (good j u hu) (good j v hv), metric]
    · intro j s hs
      have g : Good p (z s) := wind_good.smul hs
      rw [dist_push, ←run_together m (D j) g.reg (tg s), dist_run _ _ (good j s hs) g, add_sub_cancel_right]
  · rw [show (fun j => push e (m.run (D j) (x j + z t))) = _ from funext E]
    refine Course.toward (fun _ => True) (fun j s => m.pads w (D j) (x j + z s))
      (fun s => m.pads w (Dress.refl p I) (z s)) w₀ k (fun _ _ => trivial) ?_ ?_
    · intro j u v _ _
      rw [dist_pads _ _ _ (tiled j u) (tiled j v), metric]
    · intro j s _
      have g : Tiled p b (z s) := wind_tiled _
      rw [pads_together _ _ (Dress.refl p I) (D j) g (tg s),
        dist_pads _ _ _ (tiled j s) g, add_sub_cancel_right]

end Player

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play
