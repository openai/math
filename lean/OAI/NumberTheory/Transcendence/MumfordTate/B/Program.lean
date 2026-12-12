module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.Panel

/-!
# Warped station programs

Every packet sector is an ε-panel. We give programs in station
coefficients for three choices of ε-width: a constant truncation
order (the main packet), an increasing sequence below that order,
and an increasing sequence above it. At each stage of the latter
two programs, width change and grid evaluation are exact; explicit
intertwiners are given below.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open PolyAction L
open scoped Matrix Kronecker

variable {T F U R S Sh I : Type}

/-! ### The ε-deck at a sector -/

namespace Warp

variable [Fintype T] [CommRing R] [CommRing S]
variable (W : Warp T U) (b : T → ℚ) (ι : ℚ →+* R)

/-- Construct deck from raw reader, writer, label. -/
def deck (rd : F ⊕ T → R) (wd : F → R) (lbl : R) : Deck F U R
  | none => (rd ∘ Sum.inr) ⬝ᵥ (ι ∘ b)
  | some k => Settings.set lbl
      (Sum.elim (rd ∘ Sum.inl) (fun i => ∑ t, rd (.inr t) * ι (W.slopes t i))) wd k

lemma map_deck (f : R →+* S) (κ : ℚ →+* S) (rd : F ⊕ T → R) (wd : F → R) (lbl : R) :
    f ∘ W.deck b ι rd wd lbl = W.deck b κ (f ∘ rd) (f ∘ wd) (f lbl) := by
  rw [Subsingleton.elim κ (f.comp ι)]
  funext k
  rcases k with (_|((_|(_|_))|_)) <;> simp [deck, Settings.set, dotProduct]

lemma put_deck [Fintype U] (rd : F ⊕ T → R) (wd : F → R) (lbl ε : R) (u : U → R) :
    ((W.deck b ι rd wd lbl).turn W.r ε).put u =
      ⟨rd ∘ Sum.inl, (rd ∘ Sum.inr) ⬝ᵥ (W.z b ι u ε) + lbl, wd⟩ := by
  ext
  · rfl
  · simp only [Settings.put, Settings.c, Settings.s, Deck.turn, deck, Settings.set,
      dotProduct, Function.comp_apply, Sum.elim_inr, z,
      mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_comm (ι _) (ε ^ _)]
    abel
  · rfl

def picks (s : Station T F Sh I R) (r : I) : Deck F U R :=
  W.deck b ι s.rd s.wd (s.lbl r)

lemma put_picks [Fintype U] (s : Station T F Sh I R) (r : I) (u : U → R) (ε : R) :
    ((W.picks b ι s r).turn W.r ε).put u = s.instr (W.z b ι u ε) r :=
  W.put_deck ..

end Warp

structure Plan (T F U : Type) where
  W : Warp T U
  script : Script T F

namespace Plan
variable (P : Plan T F U) [Fintype U]

abbrev len := P.script.len

/-- Number of station parameter coefficients. -/
def terms (k : ℕ) := 4 * width k P.len + 1

def boost := 4 + 4*P.W.r + Fintype.card U
def front := P.boost * 2^P.len

def low (k i : ℕ) := P.boost * width k i

/-- Shape, with extra degrees the same as the low ε width. -/
abbrev shape (k i : ℕ) : Shape := ⟨width k i, P.low k i⟩

/-- Length of the ε truncation in the main packet. -/
def depth (k : ℕ) := P.front * k

/-- Main widths. -/
abbrev flat (k : ℕ) (_ : ℕ) := P.depth k

def high (k i : ℕ) := P.depth k + P.low k i

/-- Larger grid size. -/
def fence (k : ℕ) := 2 * P.depth k

section

variable {k i : ℕ}

omit [Fintype U] in
lemma width_mono (hi : i ≤ P.len) : width k i ≤ width k P.len := by
  rw [width_eq, width_eq]
  gcongr

omit [Fintype U] in
lemma degree_lt (hi : i ≤ P.len) : 4 * width k i < P.terms k :=
  Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (P.width_mono hi))

lemma boost_pos : 0 < P.boost := by unfold boost; omega
lemma front_pos : 0 < P.front := Nat.mul_pos P.boost_pos (by positivity)

lemma depth_pos (hk : 0 < k) : 0 < P.depth k := Nat.mul_pos P.front_pos hk

lemma low_le (hi : i ≤ P.len) : P.low k i ≤ P.depth k := by
  rw [low, depth, front, mul_assoc, ← width_eq]
  exact Nat.mul_le_mul_left _ (P.width_mono hi)

lemma le_high : P.depth k ≤ P.high k i := Nat.le_add_right ..

lemma high_le (hi : i ≤ P.len) : P.high k i ≤ P.fence k := by
  rw [high, fence, two_mul]
  exact Nat.add_le_add_left (P.low_le hi) _

lemma fits : (P.shape k i).Fits (P.shape k (i+1)) := by
  simp only [Shape.Fits, low, width_succ, two_mul (width ..), mul_add]
  exact ⟨le_rfl, Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (by unfold boost; omega)) _⟩

lemma low_fits : 4 * width k i * P.W.r + P.low k i ≤ P.low k (i+1) := by
  rw [mul_right_comm, low, low, width_succ, two_mul, mul_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by unfold boost; omega)) _

lemma high_fits : 4 * width k i * P.W.r + P.high k i ≤ P.high k (i+1) := by
  rw [high, high, add_left_comm]
  exact Nat.add_le_add_left P.low_fits _

end

abbrev row (k : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  (P.shape k i).pack F U (w i)

abbrev line (Sh : Type) (k : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  Sh × P.row k w i

variable (k : ℕ) (w : ℕ → ℕ)

def panel (i : ℕ) (y : Mem T F k (i+1)) (x : Mem T F k i) :
    Panel T F (P.shape k i) (P.shape k (i+1)) :=
  ⟨P.script.op i, x, y⟩

variable [Fintype T] [Fintype F] [Fintype I] [CommRing R] [CommRing S]
  (b : T → ℚ) (ι : ℚ →+* R) (s : Station T F Sh I R)

/-- Full packet program. -/
def steps (a : ℕ → R) :
    Steps (P.line Sh k w) (Mem T F k) R :=
  fun i => if i < P.len then Matrix.of fun h j =>
    (∑ r, s.D r ⊗ₖ (P.panel k i h.2 j.2).run P.W.r
      (w (i+1)) (w i) (P.W.picks b ι s r) (a i)) h.1 j.1
    else 0

/-- Program of one coefficient. -/
def pieces (n : Fin (P.terms k)) :
    Steps (P.line Sh k w) (Mem T F k) R :=
  fun i => if i < P.len then Matrix.of fun h j =>
    (∑ r, s.D r ⊗ₖ (P.panel k i h.2 j.2).runPiece P.W.r
      (w (i+1)) (w i) (P.W.picks b ι s r) n) h.1 j.1
    else 0

lemma bR_steps (a : ℕ → R) {i : ℕ} (hi : i < P.len) (y x) :
    bR (P.steps k w b ι s a i) y x =
      ∑ r, s.D r ⊗ₖ (P.panel k i y x).run P.W.r
        (w (i+1)) (w i) (P.W.picks b ι s r) (a i) := by
  rw [steps, ite_eq_left hi]
  rfl

lemma bR_pieces (n) {i : ℕ} (hi : i < P.len) (y x) :
    bR (P.pieces k w b ι s n i) y x =
      ∑ r, s.D r ⊗ₖ (P.panel k i y x).runPiece P.W.r
        (w (i+1)) (w i) (P.W.picks b ι s r) n := by
  rw [pieces, ite_eq_left hi]
  rfl

lemma map_pieces (f : R →+* S) (κ : ℚ →+* S) (n i) :
    (P.pieces k w b ι s n i).map f = P.pieces k w b κ (s.map f) n i := by
  rw [pieces, pieces]
  split
  · ext
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Matrix.map_apply (f := f), map_tensor, Panel.map_runPiece, Warp.picks,
      P.W.map_deck b ι f κ]
    rfl
  · exact Matrix.map_zero _ (map_zero f)

lemma steps_sum (a : ℕ → R) (i) :
    P.steps k w b ι s a i =
      ∑ n : Fin (P.terms k), (a i)^n.val • P.pieces k w b ι s n i := by
  by_cases hi : i < P.len
  · ext
    simp only [steps, pieces, ite_eq_left hi, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Panel.run_sum (s := P.shape k i) _ _ _ _ _ _ (P.degree_lt hi.le),
      ← Fin.sum_univ_eq_sum_range, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · simp [steps, pieces, hi]

/-- Block expansion of the original program. -/
lemma bR_standard (z : T → R) (a : ℕ → R) (i y x) :
    bR (s.steps z P.script a k i) y x =
      ∑ r, s.D r ⊗ₖ bR ((s.instr z r).mat (P.panel k i y x).op (a i)
        (width k i) (width k (i+1))) y x := by
  ext
  simp [bR, Station.steps, layout, Station.mat, Matrix.sum_apply, panel]

variable [DecidableEq U] [DecidableEq F] [Fintype Sh] [DecidableEq Sh]

private lemma through {A B C D : Type} [Fintype A] [Fintype B]
    (M : I → Matrix Sh Sh R) (L : I → Matrix A C R) (N : I → Matrix D B R)
    (u : Matrix D A R) (v : Matrix B C R)
    (h : ∀ r, u * L r = N r * v) :
    (1 ⊗ₖ u) * (∑ r, M r ⊗ₖ L r) = (∑ r, M r ⊗ₖ N r) * (1 ⊗ₖ v) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, h]

variable (R) in
def switch (v : ℕ → ℕ) (i : ℕ) : Matrix (P.row k w i) (P.row k v i) R :=
  Eps.cut R _ _ ⊗ₖ 1

omit [Fintype T] [Fintype F] in
lemma map_switch (f : R →+* S) (v i) :
    (P.switch R k w v i).map f = P.switch S k w v i := by
  ext
  simp [switch, Eps.cut, Matrix.one_apply, apply_ite f]

omit [Fintype T] in
lemma switch_split (v i) (h : w i ≤ v i) :
    P.switch R k w v i * P.switch R k v w i = 1 := by
  rw [switch, switch, ← Matrix.mul_kronecker_mul, Eps.cut_mul_cut h,
    Matrix.one_mul, Matrix.one_kronecker_one]

variable (a : ℕ → R) {i : ℕ}

lemma low_through (hi : i < P.len) (y x) :
    (1 ⊗ₖ P.switch R k (P.flat k) (P.low k) (i+1)) *
      bR (P.steps k (P.low k) b ι s a i) y x =
        bR (P.steps k (P.flat k) b ι s a i) y x *
          (1 ⊗ₖ P.switch R k (P.flat k) (P.low k) i) := by
  rw [bR_steps (hi := hi), bR_steps (hi := hi)]
  refine through _ _ _ _ _ fun r => ?_
  exact Panel.run_include _ _ _ P.low_fits (P.low_le hi.le)

lemma high_through (hi : i < P.len) (y x) :
    (1 ⊗ₖ P.switch R k (P.flat k) (P.high k) (i+1)) *
      bR (P.steps k (P.high k) b ι s a i) y x =
        bR (P.steps k (P.flat k) b ι s a i) y x *
          (1 ⊗ₖ P.switch R k (P.flat k) (P.high k) i) := by
  rw [bR_steps (hi := hi), bR_steps (hi := hi)]
  refine through _ _ _ _ _ fun r => ?_
  exact Panel.run_project _ _ _ P.le_high

lemma cap_through (u : U → R) (ε : R) (hi : i < P.len)
    (hw : 4 * width k i * P.W.r + w i ≤ w (i+1)) (y x) :
    (1 ⊗ₖ endCap _ _ _ u ε) * bR (P.steps k w b ι s a i) y x =
      bR (s.steps (P.W.z b ι u ε) P.script a k i) y x * (1 ⊗ₖ endCap _ _ _ u ε) := by
  rw [bR_steps (hi := hi), bR_standard]
  refine through _ _ _ _ _ fun r => ?_
  rw [Panel.run_cap _ _ _ _ _ P.fits hw, Panel.feed, Warp.put_picks]
  rfl

end Plan

/-! ### Normalization of the dimension budget -/

namespace Plan

open Fintype

variable (P : Plan T F U) [Fintype U] {k i : ℕ}

lemma fence_eq : P.fence k = (2 * P.front) * k := (Nat.mul_assoc ..).symm

lemma le_fence : k ≤ P.fence k := by
  rw [P.fence_eq]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) P.front_pos)

lemma low_lt (hk : 0 < k) (hi : i ≤ P.len) : P.low k i < P.fence k := by
  have := P.low_le (k := k) hi
  rw [fence, two_mul]
  have := P.depth_pos hk
  omega

variable [Fintype T] [Fintype F]

def cost := (2 * P.front) ^ (2 * (card T + card F))

lemma cost_pos : 0 < P.cost :=
  Nat.pow_pos (Nat.mul_pos (by decide) P.front_pos)

lemma budget (hk : 0 < k) (hi : i ≤ P.len) (ht : card T = card U + 2) :
    k * card (P.row k (P.flat k) i) * card (Mem T F k i) ≤
      P.cost * k ^ (2 * (card T + card F)) := by
  rw [cost, ← mul_pow, ← P.fence_eq]
  have dl := P.low_lt hk hi
  have dw : width k i < P.fence k :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ P.boost_pos) dl
  unfold row Shape.pack Shape.rows Mem
  rw [card_prod, card_fin, card_prod]
  rw [show 2 * (card T + card F) =
    1 + (1 + (card U + card F)) + card (T ⊕ F) by rw [card_sum]; omega]
  simp only [pow_add, pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul P.le_fence
    (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      (Nat.mul_le_mul
        ((Mon.card_le U _).trans (Nat.pow_le_pow_left dl _))
        ((Mon.card_le F _).trans (Nat.pow_le_pow_left dw _)))))
    ((Mon.card_le ..).trans (Nat.pow_le_pow_left dw _))

lemma grid_budget [DecidableEq U] {g : ℕ} (hg : g ≤ P.fence k)
    (ht : card T = card U + 2) :
    card (Grid U g) * k ≤ P.cost * k ^ card T := by
  calc
    _ ≤ P.fence k ^ card T := by
      unfold Grid; rw [card_prod, card_fun, card_fin, ht, pow_succ, pow_succ']
      gcongr
      exact P.le_fence
    _ ≤ _ := by
      rw [P.fence_eq, mul_pow, cost]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.mul_pos (by decide) P.front_pos)
        (by omega))

end Plan

end OAI.NumberTheory.Transcendence.MumfordTate.B
