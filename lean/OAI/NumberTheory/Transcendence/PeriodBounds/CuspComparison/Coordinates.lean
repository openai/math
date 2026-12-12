module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.DigitEntropy

/-! # Digit residue in ribbons
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

variable {ι κ : Type}
local notation "b₀" => Digit.val

variable (B : DigitBand ι) (lead : κ ↪ ι) (d : ℕ)

omit [Digit] in
lemma slot_on (j) : slot B lead d (lead j) = Region.dark d := by simp [slot]

omit [Digit] in
lemma slot_rest {i} (hi : i ∉ Set.range lead) : slot B lead d i = .point (B i).hi := by
  simp [slot, hi]

omit [Digit] in
lemma len_slot (j) : (slot B lead d (lead j)).len = d := by
  simp [slot_on, Region.dark, Region.len]

def spoolCast {i j : ℕ} (e : i = j) : DigitRing i ≃+ DigitRing j :=
  e ▸ AddEquiv.refl _

lemma spoolCast_val {i j : ℕ} (e : i = j) (x : DigitRing i) :
    (spoolCast e x).val = x.val := by cases e; rfl

def insertSlot : Labels (slot B lead d) ≃+ (κ → DigitRing d) :=
  let c j := spoolCast (len_slot B lead d j)
  AddEquiv.ofBijective
    (⟨⟨fun x j => c j (x (lead j)), by ext; simp⟩, by intros; ext; simp⟩ :
      Labels (slot B lead d) →+ (κ → DigitRing d))
    (by
      constructor
      · intro x y h
        funext i
        by_cases hi : i ∈ Set.range lead
        · obtain ⟨j,rfl⟩ := hi
          exact (c j).injective (congrFun h j)
        · exact (Word.tiny (by simp [slot_rest B lead d hi])).allEq _ _
      · intro y
        have ex (i : ι) : ∃ x : Word (slot B lead d i),
            ∀ j, lead j = i → x.val = (y j).val := by
          by_cases hi : i ∈ Set.range lead
          · obtain ⟨j,rfl⟩ := hi
            refine ⟨(c j).symm (y j), fun k hk => ?_⟩
            obtain rfl := lead.injective hk
            rw [← spoolCast_val (len_slot B lead d k)]
            exact congrArg ZMod.val ((c k).apply_symm_apply _)
          · exact ⟨0, fun j e => (hi ⟨j,e⟩).elim⟩
        choose x hx using ex
        refine ⟨x, ?_⟩
        funext j
        apply ZMod.val_injective
        exact (spoolCast_val _ _).trans (hx _ _ rfl))

lemma width_slot [Finite κ] :
    width (Labels (slot B lead d)) = (Nat.card κ:ℝ) * Real.log ((b₀:ℝ)^d) := by
  have := Digit.prime.pos
  rw [width_congr (insertSlot B lead d).toEquiv, width, Nat.card_fun,
    Nat.card_eq_fintype_card (α := DigitRing d), ZMod.card]
  push_cast
  rw [Real.log_pow]

lemma word_next {J : Region} (y : Word J) : tick J.lo + y.xy ≤ tick J.hi := by
  rw [Word.xy, ← J.tick_len, add_comm, ← mul_add_one]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (y.val_lt)) (tick_pos _).le

lemma block_split {C : DigitBand ι} (h : C ≤ B) {i : ι} (ci : (C i).hi = 0)
    (x : Labels (B.low C.lo)) (y : Labels C) (z : Labels (B.high C.hi)) :
    let v := x.xy i + (y.xy i + z.xy i)
    Int.fract v = x.xy i + y.xy i ∧ ⌊v⌋ = (z i).val ∧ x.xy i < tick (C i).lo := by
  have hx : (B.low C.lo i).hi = (C i).lo := by
    obtain ⟨a,b⟩ := h i
    have := (C i).le
    simp only [DigitBand.low, DigitBand.lo, Region.low_hi]; omega
  have hz : z.xy i = (z i).val := by
    obtain ⟨a,b⟩ := h i
    have := (C i).le
    have : (B.high C.hi i).lo = 0 := by
      simp only [DigitBand.high, DigitBand.hi, Region.high_lo]; omega
    rw [Labels.xy, Word.xy, this, tick_zero, one_mul]
  have xb : x.xy i < tick (C i).lo := hx ▸ Word.xy_lt (x i)
  have s : x.xy i + y.xy i ∈ Set.Ico (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (Word.xy_nonneg _) (Word.xy_nonneg _)
    · rw [← tick_zero, ← ci]
      exact lt_of_lt_of_le (add_lt_add_left xb _) (word_next _)
  dsimp only
  rw [← add_assoc, hz, Int.fract_add_natCast, Int.floor_add_natCast,
    Int.floor_eq_zero_iff.mpr s, zero_add]
  exact ⟨Int.fract_eq_self.mpr s, rfl, xb⟩

private lemma blockArithmetic {j} (h : slot B lead d ≤ B)
    (x : Labels (B.low (slot B lead d).lo))
    (y : Labels (slot B lead d))
    (z : Labels (B.high (slot B lead d).hi)) :
    (↑(Int.fract (x.xy (lead j) + (y.xy (lead j) + z.xy (lead j)))):ℂ) =
      x.xy (lead j) + digit (insertSlot B lead d y j) := by
  have yxy : y.xy (lead j) = (insertSlot B lead d y j).val / (b₀:ℝ)^d := by
    have : (slot B lead d (lead j)).lo = - (d:ℤ) := congrArg Region.lo (slot_on ..)
    have v : (insertSlot B lead d y j).val = (y (lead j)).val := spoolCast_val _ _
    rw [Labels.xy, Word.xy, this, tick_neg, tick_nat, v, div_eq_inv_mul]
  rw [(block_split B h (show (slot B lead d (lead j)).hi = 0 from
    congrArg Region.hi (slot_on ..)) x y z).1, yxy, digit]
  push_cast
  rfl

variable {B lead d}

lemma Direct.predict {D} {z : κ → Labels B → ℂ}
    (g : Direct lead d D z) (j : κ) :
    let e := (B.cut (slot B lead d).lo).split
    let b := (DigitBand.finish g.room).split
    Refines (fun x => (e x).1)
      (fun x => z j x - digit (insertSlot B lead d (b (e x).2).1 j)) := by
  intro e b x y h
  simp only at h ⊢
  have same : z j x - part (lead j) x = z j y - part (lead j) y := by
    apply g.depends
    intro i hi
    apply (Word.split ((B.cut (slot B lead d).lo) i)).injective
    refine Prod.ext (congrFun h i) ?_
    have : (B.high (slot B lead d).lo i).len = 0 := by
      rw [Region.len_zero]
      simp [DigitBand.high, DigitBand.lo, slot_rest B lead d hi, (B i).le]
    exact (Word.tiny this).allEq ..
  have form (x : Labels B) :
      part (lead j) x = (e x).1.xy (lead j) +
        digit (insertSlot B lead d (b (e x).2).1 j) := by
    have e₁ : (e x).1.xy (lead j) + (e x).2.xy (lead j) = x.xy (lead j) :=
      Word.split_xy ((B.cut _) _) _
    have e₂ : (b (e x).2).1.xy (lead j) + (b (e x).2).2.xy (lead j) = (e x).2.xy (lead j) :=
      Word.split_xy ((DigitBand.finish g.room) _) _
    rw [part, ← e₁, ← e₂]
    exact blockArithmetic B lead d g.room _ _ _
  rw [form, form, h] at same
  linear_combination same

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
