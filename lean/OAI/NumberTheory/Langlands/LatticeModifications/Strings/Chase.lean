module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Stair
import Mathlib.Tactic.Linarith
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Chasing masked traces down the stairs

Victory claim by recursion on U:

If the trace at an upper corner z of a U-face lives in the U-stripe,
then all entries of that face are zero in the band.
Here we say "zero" for "hits the base cut".

Drop an axis j; recursively treat the face below it. To get the
smaller stripe condition at that face's top (none choice), use the
equation at z together with every later choice striking its window.
Now that whole face is dead. For choice 1, likewise obtain a smaller
stripe at z, on its mask. We can mask the entire trace without
breaking the other equations. So recurse and kill that mask on the
upper face. Continue through all choices; the masks detect everything.

The calculation allows small errors summing on each move; we absorb
these by raising the error ceiling as we go.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open CategoryTheory.Langlands

open Kiln Dust
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable [TauDepth C] [SemTensor C] [ProfileTensor C]
variable {X D E : N} {α : Type}
variable {G : Gadget N C} [DecidableEq α] {J : Finset α}
variable {V W : Pair J → N} {R : Rack J E X V W}
variable {s : Stair G α X} {a : ∀ i, Band G (V i)} {b : ∀ i, Shutter G α (W i)}
variable {U : Finset α} {z : Bits J} {k : G.c.Cut D}
variable {M : ℕ} {e u : ℝ}
variable {p : Bits J → Mor D (X ⊗ₒ E)} {q : ∀ i, Mor D (V i ⊗ₒ E)}

/-- A column trace on an input cut, with differential low along U edges. -/
structure Trail (s : Stair G α X) (R : Rack J E X V W)
    (a : ∀ i, Band G (V i)) (b : ∀ i, Shutter G α (W i)) (k : G.c.Cut D)
    (p : Bits J → Mor D (X ⊗ₒ E)) (q : ∀ i, Mor D (V i ⊗ₒ E)) (U : Finset α) : Prop where
  wire z : G.Hits k (p z) (G.c.wr s.cut E) 0
  side i : G.Hits k (q i) (G.c.wr (a i).cut E) 0
  low i : i.j ∈ U → G.Hits k (R.row p q i) (G.c.wr (b i).base E) 0

lemma Trail.mask (h : Trail s R a b k p q U) (m : Mor E E)
    {U'} (sub : U' ⊆ U) (quiet : ∀ i, i.j ∈ U' → Quiet R m i) :
    Trail s R a b k (fun z => p z ≫ₐ X ◁ₐ m) (fun i => q i ≫ₐ _ ◁ₐ m) U' where
  wire z := hits_mask (h.wire z) m
  side i := hits_mask (h.side i) m
  low i t := by
    have d := quiet i t
    have g := hits_mask (h.low i (sub t)) m
    simp only [Rack.row, Mor.seq_assoc]
    rw [d.lo, d.hi, d.side]
    simpa only [Rack.row, Mor.add_seq, Mor.sub_seq, Mor.seq_assoc] using g

namespace Audition

variable {r : ℕ+} {i : Pair J}

def pick (i : Pair J) : Option (Fin r) → Bits J
  | none => i.lo
  | some _ => i.hi

-- Avoid b i metavariables: variable single shutter
variable {d : Shutter G α (W i)} (c : Audition s R i d r e)

def clip (p : Bits J → Mor D (X ⊗ₒ E)) :
    Option (Fin r) → Bits J → Mor D (X ⊗ₒ E)
  | none => p
  | some l => fun z => p z ≫ₐ X ◁ₐ c.m.mask l

abbrev atPick (p : Bits J → Mor D (X ⊗ₒ E)) (l) := c.clip p l (pick i l)

abbrev sound (p : Bits J → Mor D (X ⊗ₒ E)) (l) := c.atPick p l ≫ₐ c.f l

lemma hi_eq_sum (p : Bits J → Mor D (X ⊗ₒ E)) :
    p i.hi ≫ₐ R.hi i = ∑ l, c.sound p (some l) := by
  rw [c.hi, Mor.seq_sum]
  exact Finset.sum_congr rfl (fun _ _ => (Mor.seq_assoc ..).symm)

lemma diff_eq (p : Bits J → Mor D (X ⊗ₒ E)) (q : ∀ i, Mor D (V i ⊗ₒ E)) :
    R.row p q i - (q i ≫ₐ R.side i) =
      c.sound p none - ∑ l, c.sound p (some l) := by
  rw [Rack.row, add_sub_cancel_right, c.hi_eq_sum, c.lo]
  rfl

lemma clip_trail (h : Trail s R a b k p q U) (l) :
    ∃ q', Trail s R a b k (c.clip p l) q' (U.erase i.j) := by
  cases l with
  | none => exact ⟨q, h.wire, h.side, fun i t => h.low i (Finset.mem_of_mem_erase t)⟩
  | some l =>
    exact ⟨_, h.mask _ (Finset.erase_subset _ _)
      (fun i' t => c.quiet l i' (Finset.mem_erase.mp t).1)⟩

end Audition

def stride (M : ℕ) : ℝ := 2 * (M : ℝ) + 3

lemma stride_ge (M : ℕ) : 1 ≤ stride M := by
  unfold stride
  linarith only [Nat.cast_nonneg (α := ℝ) M]

/-- Shift one choice down a stair. -/
lemma Audition.drop {i : Pair J} {r : ℕ+} (c : Audition s R i (b i) r e)
    (side : Kiln.Side (a i) (b i).toScreen (R.side i) e)
    (bound : (r : ℕ) ≤ M) (up : 0 ≤ u) (eu : e ≤ u)
    (sub : U ⊆ J) (ju : i.j ∈ U)
    (h : Trail s R a b k p q U)
    (top : G.Hits k (p i.hi) (G.c.wr (s.stripe U) E) u)
    (l) (prev : ∀ t, key t < key l → G.Hits k (c.atPick p t) (G.c.wr s.base E) u) :
    G.Hits k (c.atPick p l) (G.c.wr (s.stripe (U.erase i.j)) E) (stride M * u) := by
  have src : G.Hits k (c.atPick p l) (G.c.wr (s.fromCut U (key l)) E) u := by
    cases l
    · exact (h.wire i.lo).up up
    · exact hits_mask top _
  have base := (b i).base_off.trans ((b i).always U (key l))
  have known := ((h.low i ju).mono (G.c.wr_mono base)).sub
    (((h.side i).seq side.shifts).mono (G.c.wr_mono ((b i).always U (key l))))
  rw [c.diff_eq, zero_add, zero_add] at known
  have mute (t) (ne : t ≠ l) :
      G.Hits k (c.sound p t) (G.c.wr ((b i).win U (key l)) E) (u+e) := by
    rcases lt_or_gt_of_ne ((key_injective _).ne ne) with lt|gt
    · exact ((prev t lt).seq (c.strike t).base).mono (G.c.wr_mono base)
    · cases t with
      | none => exact (Nat.not_lt_zero _ gt).elim
      | some t => exact (hits_mask top _).seq ((c.strike (some t)).later sub ju _ gt)
  refine (((c.strike l).falls sub ju).hit src (hits_recover known mute)).up ?_
  unfold stride
  have m : ((r : ℕ) : ℝ) * (u+e) ≤ M * (u+u) :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl eu) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (add_nonneg up up))
  linarith only [m, eu]

/-! ### Elementary row bounds -/

namespace Audition

variable {i : Pair J} {r : ℕ+} {d : Shutter G α (W i)}
variable (c : Audition s R i d r e)

lemma hits_pick {A} (hp : ∀ z, G.Hits k (p z) (G.c.wr A E) u) (l) :
    G.Hits k (c.atPick p l) (G.c.wr A E) u := by
  cases l
  · exact hp i.lo
  · exact hits_mask (hp i.hi) _

lemma hits_diff {A} (q : ∀ i, Mor D (V i ⊗ₒ E)) (up : 0 ≤ u) (bd : (r : ℕ) ≤ M)
    (out : ∀ l, G.Hits k (c.sound p l) A u) :
    G.Hits k (R.row p q i - q i ≫ₐ R.side i) A (u + M * u) := by
  have burn := (out none).sub (hits_sum (t := Finset.univ) (fun l _ => out (some l)))
  rw [← c.diff_eq p q, Finset.card_univ, Fintype.card_fin] at burn
  exact burn.up (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bd) up))

end Audition

lemma Exam.sends (t : Exam s R a b M e) (ep : 0 ≤ e)
    (hp : ∀ z, G.Hits k (p z) (G.c.wr s.cut E) 0)
    (hq : ∀ i, G.Hits k (q i) (G.c.wr (a i).cut E) 0)
    (i : Pair J) :
    G.Hits k (R.row p q i) (G.c.wr (b i).cut E) (((M : ℝ)+2)*e) := by
  obtain ⟨r,bd,⟨c⟩⟩ := t.pair i
  have out (l) : G.Hits k (c.sound p l) (G.c.wr (b i).cut E) e := by
    exact ((c.hits_pick hp l).seq (c.strike l).sends).up (zero_add _).le
  have charge := (c.hits_diff q ep bd out).add ((hq i).seq (t.side i).sends)
  rw [sub_add_cancel] at charge
  exact charge.up (by linarith only)

lemma Exam.return_side (t : Exam s R a b M e) (up : 0 ≤ u) (eu : e ≤ u)
    (h : Trail s R a b k p q J)
    (hp : ∀ z, G.Hits k (p z) (G.c.wr s.base E) u)
    (i : Pair J) : G.Hits k (q i) (G.c.wr (a i).base E) (stride M * u) := by
  obtain ⟨_,bd,⟨c⟩⟩ := t.pair i
  have out (l) : G.Hits k (c.sound p l) (G.c.wr (b i).base E) (u+u) :=
    ((c.hits_pick hp l).seq (c.strike l).base).up (add_le_add le_rfl eu)
  have pass := (h.low i i.mates.mem).sub (c.hits_diff q (add_nonneg up up) bd out)
  rw [sub_sub_cancel] at pass
  exact ((t.side i).detects.hit (h.side i) pass).up (by unfold stride; linarith only [eu])

/-! ### Dropping an axis -/

def meter (M : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (M+1 : ℝ) * (meter M n * stride M) ^ (M+1)

lemma meter_ge (M n : ℕ) : 1 ≤ meter M n := by
  induction n with
  | zero => exact le_rfl
  | succ _ ih =>
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le ih (stride_ge _)))

private def under (U : Finset α) (z w : Bits J) :=
  w.val ⊆ z.val ∧ ∀ x ∈ z.val, x ∉ w.val → x ∈ U

omit [DecidableEq α] in
private lemma self_under (U : Finset α) (z : Bits J) : under U z z :=
  ⟨Finset.Subset.rfl, fun _ x n => (n x).elim⟩

open Audition

variable {i : Pair J} {r : ℕ+}

private lemma rebuild (c : Audition s R i (b i) r e)
    (bd : (r : ℕ) ≤ M) (up : 0 ≤ u)
    (h : ∀ l w, under (U.erase i.j) (pick i l) w →
      G.Hits k (c.clip p l w) (G.c.wr s.base E) u) {w} (hw : under U i.hi w) :
    G.Hits k (p w) (G.c.wr s.base E) ((M+1 : ℝ) * u) := by
  by_cases j : i.j ∈ w.val
  · have v : under (U.erase i.j) i.hi w := ⟨hw.1, fun x hi n =>
      Finset.mem_erase.mpr ⟨fun e => n (e.symm ▸ j), hw.2 x hi n⟩⟩
    exact (hits_detect (m := c.m) (fun l => h (some l) w v)).up
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr bd).trans
        (le_add_of_nonneg_right zero_le_one)) up)
  · refine (h none w ?_).up
      (le_mul_of_one_le_left up (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    change under _ i.lo _
    unfold under at hw
    rw [← i.mates.eq] at hw
    refine ⟨fun x xw =>
      (Finset.mem_insert.mp (hw.1 xw)).resolve_left (fun e => j (e ▸ xw)), ?_⟩
    intro x lo n
    exact Finset.mem_erase.mpr ⟨fun e => i.mates.notMem (e ▸ lo),
      hw.2 x (Finset.mem_insert_of_mem lo) n⟩

private lemma pick_upper (sub : U ⊆ i.hi.val) (l : Option (Fin r)) :
    U.erase i.j ⊆ (pick i l).val := by
  intro x xU
  have hi := sub (Finset.mem_of_mem_erase xU)
  cases l
  · rw [← i.mates.eq] at hi
    exact (Finset.mem_insert.mp hi).resolve_left (Finset.mem_erase.mp xU).1
  · exact hi

private lemma edge {n} (size : U.card = n+1) (sub : U ⊆ z.val) :
    ∃ i : Pair J, i.hi = z ∧ i.j ∈ U := by
  obtain ⟨j,t⟩ := Finset.card_pos.mp (show 0 < U.card by rw [size]; exact Nat.succ_pos _)
  exact ⟨⟨j, ⟨_, Finset.mem_powerset.mpr ((Finset.erase_subset j _).trans z.sub)⟩,
    z, Finset.notMem_erase _ _, Finset.insert_erase (sub t)⟩, rfl, t⟩

private lemma victory (t : Exam s R a b M e) (ep : 0 ≤ e)
    {n} (size : U.card = n) (eu : e ≤ u)
    (h : Trail s R a b k p q U) (sub : U ⊆ z.val)
    (top : G.Hits k (p z) (G.c.wr (s.stripe U) E) u) :
    ∀ w, under U z w → G.Hits k (p w) (G.c.wr s.base E) (meter M n * u) := by
  induction n generalizing U u z p q with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp size
    rintro w ⟨hw,e⟩
    obtain rfl : w = z :=
      Subtype.ext (hw.antisymm fun x hz => Classical.byContradiction fun n =>
        Finset.notMem_empty x (e x hz n))
    rw [s.blank] at top
    rwa [meter, one_mul]
  | succ n ih =>
    obtain ⟨i,rfl,ji⟩ := edge size sub
    obtain ⟨r₁, bd, ⟨c⟩⟩ := t.pair i
    have next : (U.erase i.j).card = n := by
      rw [Finset.card_erase_of_mem ji, size, Nat.add_sub_cancel]
    let step := meter M n * stride M
    have step₁ : 1 ≤ step := one_le_mul_of_one_le_of_one_le (meter_ge ..) (stride_ge _)
    have up := ep.trans eu
    let pass (v : ℕ) := step ^ v * u
    have high (v) : u ≤ pass v := le_mul_of_one_le_left up (one_le_pow₀ step₁)
    have sweep (v) : ∀ l, key l < v → ∀ w, under (U.erase i.j) (pick i l) w →
        G.Hits k (c.clip p l w) (G.c.wr s.base E) (pass v) := by
      induction v with
      | zero => exact fun l hl => (Nat.not_lt_zero _ hl).elim
      | succ v cursor =>
        intro l hl
        have ev := eu.trans (high v)
        have clip := c.drop (t.side i) bd (ep.trans ev) ev
          (sub.trans i.hi.sub) ji h (top.up (high v)) l
          (fun l' lt => cursor l' (lt.trans_le (Nat.le_of_lt_succ hl)) _ (self_under ..))
        obtain ⟨_, trail⟩ := c.clip_trail h l
        have stepPass : pass (v+1) = meter M n * (stride M * pass v) := by
          unfold pass step
          rw [pow_succ', mul_assoc, mul_assoc]
        rw [stepPass]
        exact ih next (ev.trans (le_mul_of_one_le_left (ep.trans ev) (stride_ge _)))
          trail (pick_upper sub l) clip
    intro w hw
    rw [meter, mul_assoc]
    exact rebuild (b := b) c bd (up.trans (high (M+1)))
      (fun l => sweep (M+1) l (Nat.lt_succ_of_le ((key_le _).trans bd))) hw

lemma Exam.win (t : Exam s R a b M e) (ep : 0 ≤ e)
    (h : Trail s R a b k p q J)
    (top : G.Hits k (p (Bits.top J)) (G.c.wr (s.stripe J) E) 0) :
    (∀ w, G.Hits k (p w) (G.c.wr s.base E) (meter M J.card * e)) ∧
    (∀ i, G.Hits k (q i) (G.c.wr (a i).base E) (stride M * (meter M J.card * e))) := by
  have x (w) := victory t ep rfl le_rfl h Finset.Subset.rfl (top.up ep) w
    ⟨w.sub, fun _ j _ => j⟩
  have eu := le_mul_of_one_le_left ep (meter_ge M J.card)
  exact ⟨x, t.return_side (ep.trans eu) eu h x⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
