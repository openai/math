module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Walk
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FlagGhost

/-!
# Flag walks in segments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Analysis.Langlands


section

variable {A B : Alphabet} {R S : Rack}

/-- A short hop, adding `1/h` times each of `h` shots. -/
def hop {h : ℕ} (x : R.Flag A) (s : Fin h → R.Flag A) :
    Fin (h+1) → R.Flag A :=
  walk x (fun j y => y + (s j).scale h⁻¹)

variable {n h : ℕ}

@[simp] lemma hop_zero (x : R.Flag A) (s : Fin h → R.Flag A) :
    hop x s 0 = x := rfl

lemma hop_step (x : R.Flag A) (s : Fin h → R.Flag A) (j : Fin h) :
    hop x s j.succ = hop x s j.castSucc + (s j).scale h⁻¹ := rfl

/-- Compose hops; the subscript counts *completed* segments. -/
def march (x : R.Flag A) (s : Fin n → Fin h → R.Flag A) :
    Fin (n+1) → R.Flag A :=
  walk x (fun i y => hop y (s i) (Fin.last h))

@[simp] lemma march_zero (x : R.Flag A) (s : Fin n → Fin h → R.Flag A) :
    march x s 0 = x := rfl

lemma march_step (x : R.Flag A) (s : Fin n → Fin h → R.Flag A) (i : Fin n) :
    march x s i.succ = hop (march x s i.castSucc) (s i) (Fin.last h) := rfl

lemma hop_map (f : R.Flag A → S.Flag B) (x : R.Flag A) (s : Fin h → R.Flag A)
    (t : Fin h → S.Flag B)
    (step : ∀ j y, f (y + (s j).scale h⁻¹) = f y + (t j).scale h⁻¹)
    (j : Fin (h+1)) :
    f (hop x s j) = hop (f x) t j :=
  walk_map f x _ _ step j

lemma march_map (f : R.Flag A → S.Flag B) (x : R.Flag A) (s : Fin n → Fin h → R.Flag A)
    (t : Fin n → Fin h → S.Flag B)
    (step : ∀ i j y, f (y + (s i j).scale h⁻¹) = f y + (t i j).scale h⁻¹)
    (i : Fin (n+1)) :
    f (march x s i) = march (f x) t i :=
  walk_map f x _ _ (fun i y => hop_map f y _ _ (step i) _) i

lemma hop_dist (x y : R.Flag A) (s : Fin h → R.Flag A) (j : Fin (h+1)) :
    dist (hop x s j) (hop y s j) ≤ dist x y := by
  refine walk_dist x y _ ?_ _
  intro i a b
  rw [← Score2.coneAdd_eq, ← Score2.coneAdd_eq]
  exact (dist_coneAdd_le ..).trans_eq (by rw [dist_self, add_zero])

lemma march_dist (x y : R.Flag A) (s : Fin n → Fin h → R.Flag A) (i : Fin (n+1)) :
    dist (march x s i) (march y s i) ≤ dist x y :=
  walk_dist x y (fun k z => hop z (s k) (Fin.last h)) (fun _ a b => hop_dist a b _ _) _

lemma hop_exact [NeZero h] (x y : R.Flag A) (s : Fin h → R.Flag A)
    (eqn : ∀ j, x + s j = y) :
    hop x s (Fin.last h) = y ∧
    ∀ {c}, dist x 0 ≤ c → dist y 0 ≤ c → ∀ j, dist (hop x s j) 0 ≤ c := by
  let f (j : Fin h) (a : R.Flag A) := a + (s j).scale h⁻¹
  have step : ∀ j, ∃ u, coneAdd x u = y ∧ ∀ z, f j z = coneAdd z (dilate h⁻¹ u) := by
    intro j
    refine ⟨s j, ?_, ?_⟩
    · rw [Score2.coneAdd_eq]; exact eqn _
    · intro; rw [Score2.dilate_eq, Score2.coneAdd_eq]
  exact ⟨walk_last_cone x y f step, fun hx hy => walk_norm_cone x y f step hx hy⟩

/-- Induct through all previous segments and up to a given time in a final,
possibly different segment. -/
lemma ahead (p : R.Flag A → Prop) (x : R.Flag A)
    (s : Fin n → Fin h → R.Flag A) (r : Fin h → R.Flag A)
    (i : Fin (n+1)) (j : Fin (h+1))
    (base : p x)
    (step : ∀ a : Fin n, a.castSucc < i → ∀ b y, p y → p (y + (s a b).scale h⁻¹))
    (tail : ∀ b : Fin h, b.castSucc < j → ∀ y, p y → p (y + (r b).scale h⁻¹)) :
    p (hop (march x s i) r j) := by
  have early : p (march x s i) := by
    refine up_to (fun i => p (march x s i)) base i ?_
    intro a lt ih
    rw [march_step]
    refine up_to (fun b => p (hop (march x s a.castSucc) (s a) b)) ih _ ?_
    intro b _ hb
    rw [hop_step]; exact step a lt b _ hb
  refine up_to (fun b => p (hop (march x s i) r b)) early _ ?_
  intro b lt hb
  rw [hop_step]; exact tail b lt _ hb

end

/-! ### Propagation in ink -/

open Logic.Langlands.Pulse

variable [Scope] [Clock]
  {n h : ∀ [Tick], ℕ} [∀ [Tick], NeZero n] [∀ [Tick], NeZero h]

lemma ink_descent (u : ∀ [Tick], Fin (n+1) → ℝ)
    (mn : Moderate base (glim fun [Tick] => (n : ℝ)))
    (step : ∀ i : ∀ [Tick], Fin n, ink (u i.succ) ≤ ink (u i.castSucc))
    (j : ∀ [Tick], Fin (n+1)) : ink (u j) ≤ ink (u 0) := by
  let i : ∀ [Tick], Fin n := (climb_step u).choose
  have mj : Moderate base (glim fun [Tick] => (j.val : ℝ)) :=
    mn.of_le (by pulse; exact Nat.cast_nonneg _) (by
      pulse; exact_mod_cast (Nat.lt_succ_iff.mp j.isLt))
  have h := ink_mul_le_left (step i) mj (by pulse; exact Nat.cast_nonneg _)
  rw [← sub_nonpos, ← ink_sub] at h
  refine le_trans ?_ (add_le_of_nonpos_right h)
  rw [← ink_add]
  apply ink_le
  pulse; rw [← mul_sub]
  exact (climb_step u).choose_spec _

lemma ink_ascent (u : ∀ [Tick], Fin (n+1) → ℝ)
    (mn : Moderate base (glim fun [Tick] => (n : ℝ)))
    (step : ∀ i : ∀ [Tick], Fin n, ink (u i.castSucc) ≤ ink (u i.succ))
    (j : ∀ [Tick], Fin (n+1)) : ink (u 0) ≤ ink (u j) := by
  rw [← neg_le_neg_iff, ← ink_neg, ← ink_neg]
  refine ink_descent (fun i => -u i) mn ?_ j
  intro i; rw [ink_neg,ink_neg]; exact neg_le_neg (step i)

variable {A : ∀ [Tick], Alphabet} {R : ∀ [Tick], Rack}

omit [Clock] [∀ [Tick], NeZero h] in
lemma hinv_nn : 0 ≤ glim (fun [Tick] => (h:ℝ)⁻¹) := by pulse; positivity

lemma hinv_moderate : Moderate base (glim (fun [Tick] => (h:ℝ)⁻¹)) :=
  moderate_one.of_le hinv_nn (by
    pulse; apply inv_le_one_of_one_le₀; exact_mod_cast Nat.pos_of_neZero h)

lemma hop_dot (x y : ∀ [Tick], R.Flag A) (s : ∀ [Tick], Fin h → R.Flag A)
    (mh : Moderate base (glim fun [Tick] => (h : ℝ)))
    (step : ∀ i : ∀ [Tick], Fin h, 0 ≤ dot (s i) y)
    (j : ∀ [Tick], Fin (h+1)) : dot x y ≤ dot (hop x s j) y := by
  refine ink_ascent (fun i => pairing (hop x s i) y) mh ?_ j
  intro i
  change dot _ y ≤ dot (_ + (s i).scale h⁻¹) y
  refine le_trans (le_add_of_nonneg_right ?_) (dot_super _ _ _)
  have e := ink_mul_le_left ((ink_zero.trans_le (step i))) (hinv_moderate (h := h)) hinv_nn
  refine le_trans ?_ (e.trans ?_)
  · exact (ink_nonneg (by pulse; simp))
  · apply ink_le; pulse; rw [← Score2.dilate_eq, pairing_dilate _ _ (by positivity)]

lemma hop_shadow (w : ∀ [Tick], Fin (h+1) → R.Flag A)
    (x : ∀ [Tick], R.Flag A) (s : ∀ [Tick], Fin h → R.Flag A)
    (mh : Moderate base (glim fun [Tick] => (h : ℝ)))
    (step : ∀ i : ∀ [Tick], Fin h, Hazy (w i.succ) (w i.castSucc + (s i).scale h⁻¹))
    (j : ∀ [Tick], Fin (h+1)) :
    gap (w j) (hop x s j) ≤ gap (w 0) x := by
  refine ink_descent (fun i => dist (w i) (hop x s i)) mh ?_ j
  intro i
  change gap (w i.succ) (hop x s i.castSucc + (s i).scale h⁻¹) ≤ _
  rw [(step i).gsubst]
  exact gap_tr ..

variable {B : ∀ [Tick], Alphabet} {S : ∀ [Tick], Rack}

lemma march_shadow
    (f : ∀ [Tick], S.Flag B → R.Flag A) (z : ∀ [Tick], S.Flag B)
    (r : ∀ [Tick], Fin n → Fin h → S.Flag B)
    (x : ∀ [Tick], R.Flag A) (s : ∀ [Tick], Fin n → Fin h → R.Flag A)
    (mn : Moderate base (glim fun [Tick] => (n : ℝ)))
    (mh : Moderate base (glim fun [Tick] => (h : ℝ)))
    (step : ∀ (i : ∀ [Tick], Fin n) (j : ∀ [Tick], Fin h),
      let w : ∀ [Tick], Fin (h+1) → R.Flag A :=
        fun t => f (hop (march z r i.castSucc) (r i) t)
      Hazy (w j.succ) (w j.castSucc + (s i j).scale h⁻¹))
    (i : ∀ [Tick], Fin (n+1)) :
    gap (f (march z r i)) (march x s i) ≤ gap (f z) x := by
  refine ink_descent (fun i => dist (f (march z r i)) (march x s i)) mn ?_ i
  intro i
  exact hop_shadow (fun t => f (hop (march z r i.castSucc) (r i) t))
    (march x s i.castSucc) (s i) mh (step i) (Fin.last h)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
