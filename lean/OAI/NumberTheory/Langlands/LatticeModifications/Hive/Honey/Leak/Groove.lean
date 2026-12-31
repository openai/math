module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Leak
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.HorizonRead
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette

/-!
# One-leg delay calculus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Leak

open Matrix FieldSetup Digit Cursor Real

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {a : S.QuakeShape} {s : Bool}

lemma delay_pos {t} (ht : Ordered p a s t) (i) : 0 < delay S i t :=
  log_pos (lt_add_of_pos_right _ (ht.1.basic.slack_pos (Nat.zero_lt_succ _) (Nat.le_add_right 3 2)))

section Clock

variable (t : S.clock.Color) (i : S.Leg)

local notation "A" => S.dial t none
local notation "B" => S.dial t (groove S i)

lemma groove_t₁ :
    (B).t₁ i = (A).t₁ i + delay S i t :=
  S.clock.wiggle_self ..

lemma groove_t₁' {j} (h : j ≠ i) :
    (B).t₁ j = (A).t₁ j :=
  S.clock.wiggle_of_ne _ _ _ (fun e => h (Sum.inl.inj (congrArg Sigma.fst e)))

lemma groove_t₂ (j) : (B).t₂ j = (A).t₂ j :=
  S.clock.wiggle_of_ne _ _ _ fun e => (by decide : (2:ℕ) ≠ 1)
    (congrArg (fun k : S.clock.Jump => k.2.val) e)

lemma groove_t₃ (j) : (B).t₃ j = (A).t₃ j :=
  S.clock.wiggle_of_ne _ _ _ fun e => (by decide : (3:ℕ) ≠ 1)
    (congrArg (fun k : S.clock.Jump => k.2.val) e)

private lemma pa (l) : (A).power l = 0 := rfl
private lemma pb (l) : (B).power l = 0 := rfl

lemma groove_coil (z : S.clock.Panel → (FrameC p)ˣ) (v) :
    Coil.main (B) z v = Coil.main (A) z v := by
  simp only [Coil.main, Coil.leg, Coil.extra, groove_t₂, groove_t₃, pa, pb, pow_zero]

lemma groove_mainR :
    (Fintype.card S.Main : ℝ) * (B).mainR =
      Fintype.card S.Main * (A).mainR + delay S i t := by
  have h : (Fintype.card S.Main : ℝ) ≠ 0 := by positivity
  simp_rw [Dial.mainR, groove_t₂, groove_t₃, Dial.extraR, pa, pb, Nat.cast_zero, zero_mul]
  rw [mul_add, mul_div_cancel₀ _ h, mul_add, mul_div_cancel₀ _ h,
    add_assoc, add_right_inj, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · rw [sub_sub_sub_cancel_right, groove_t₁, add_sub_cancel_left]
  · intro j _ ne
    rw [groove_t₁' t i ne, sub_self]
  · simp

end Clock

section Swing

variable (t : S.clock.Color)
local notation "e" => Arrangement.legEquiv (a.arr s)
variable (i : (a.profile s).Leg)
local notation "I" => e i
local notation "A" => S.dial t none
local notation "B" => S.dial t (groove S I)

def swapMark {n : ℕ} (j : Fin n) (down : Bool) : Fin (n+1) × Fin (n+1) :=
  if down then (j.castSucc, j.succ) else (j.succ, j.castSucc)

local notation "mark" => swapMark i (Step.down (a.step I))
local notation "pre" => (fun k : ℤ => (k, i.castSucc, i.castSucc))

/-- Either both dials read in the same cursor location, or they read just
after, resp. just before the first expansion of leg i, in some common turn
(which need not be the turn used in the explicit definition of cursor B). -/
lemma reading (ht : Ordered p a s t)
    (hA : Ready (a.arr s) p A) (hB : Ready (a.arr s) p B) (v : ℝ) :
    (∃ z, Read (a.arr s) p A v z ∧ Read (a.arr s) p B v z) ∨
    ∃ k : ℤ, (A).t₁ I < v + k * logP p ∧
      Read (a.arr s) p A v (k, mark) ∧ Read (a.arr s) p B v (pre k) := by
  have readA := hA.read v
  have mono : (A).t₁ I ≤ (B).t₁ I := by
    rw [groove_t₁]
    exact le_add_of_nonneg_right (delay_pos ht _).le
  obtain eq | lt := (after_mono p (u := v) mono).eq_or_lt
  · left
    refine ⟨_, readA, ?_, ?_⟩
    · intro j; rw [← readA.std j]
      unfold Dial.std
      rw [groove_t₃]
      split
      · rfl
      by_cases h : e j = I
      · rw [h, eq]
      rw [groove_t₁' _ _ h]
    · intro j; rw [← readA.dual j]
      unfold Dial.dual
      rw [groove_t₃]
      split
      · by_cases h : e j = I
        · rw [h, eq]
        rw [groove_t₁' _ _ h]
      · rfl
  right
  let k := after p ((A).t₁ I) v
  have lo : (A).t₁ I < v + k * logP p := after_lt ..
  have mid : (B).t₁ I ≤ (A).t₃ I := (hB.leg I).trans_eq (groove_t₃ ..)
  have b : v + k * logP p ≤ (B).t₁ I := (lt_after p).mp lt
  have hw : (a.slab p s (A).color (b := none) (.inl (i,true))).Hit p k v := by
    constructor
    · change (a.round p s (A).color none).left i.castSucc < _
      rwa [a.main_left]
    · exact b.trans mid
  have cm : main (a.arr s) p A v = (k, mark) := by
    rw [a.read_main hA hw, Profile.reading,
      show (a.profile s).word.get i = a.step I from (a.arr s).word_get _]
    rfl
  rw [cm] at readA
  refine ⟨k, lo, readA, ?_⟩

  have lane (w : S.Leg → ℝ) (lw : ∀ j, w j ∈ Set.Icc ((B).t₁ j) ((B).t₃ j)) :
      At (a.arr s) p w v k i.castSucc := by
    intro j
    obtain ⟨l,r⟩ := lw (e j)
    rw [groove_t₃] at r
    split
    · rename_i lt
      rw [after_eq]
      exact ⟨(r.trans (((a.arr s).order_pairwise _).mp hA.order _ _ lt)).trans_lt lo,
        (b.trans (hB.leg I)).trans ((hB.spread _ _).trans (by gcongr))⟩
    · rename_i ge
      have vJ : (B).t₁ I ≤ (B).t₁ (e j) := by
        obtain rfl | lt := (show i ≤ j from Nat.le_of_not_gt ge).eq_or_lt
        · exact le_rfl
        · exact (hB.leg _).trans (((a.arr s).order_pairwise _).mp hB.order _ _ lt)
      rw [after_eq]
      constructor <;> push_cast <;> linarith [hA.spread (e j) I]
  constructor
  · exact lane _ (fun j => by unfold Dial.std; split <;> simp [hB.leg])
  · exact lane _ (fun j => by unfold Dial.dual; split <;> simp [hB.leg])

end Swing

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Leak
