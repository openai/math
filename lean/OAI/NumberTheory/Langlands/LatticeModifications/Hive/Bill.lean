module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Ration
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel.Allows

/-!
# One extraction plan

Contiguous charge zero on X, high on Y; uniform swatch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive
open Rates Filter FieldSetup Scope Real Coal

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes}

variable {m : Micro} (k : Fin m.trunc) (c : Chip)
variable (S)

def stove (t : ℝ) : (reel S k c).Temp := fun z => temp t z.2

def plan (t u : ℝ) : (reel S k c).Plan (reel S k c).plain :=
  Reel.monoPlan (fun _ => swipe) ⟨stove S k c t, -(2*u)⟩

def swatches (w : Sheet.Swatch Bool (S.Idx none)) : (reel S k c).Swatches S.chassis :=
  ⟨fun _ => w, fun _ => w⟩

structure Heat (s γ t u : ℝ) : Prop where
  pos : 0 < u
  cap : 2 ≤ Rates.cap s
  warm : 0 < t
  size : t ≤ Rates.cap s * u
  twice : 3/2 * t < depth s u
  receipt : ration S k.val c * (γ * t) = 2 * u

variable {S k c} {s γ t u : ℝ}

lemma Heat.plan_fits (h : Heat S k c s γ t u) :
    (plan S k c t u).Fits (level S k c) s u := by
  refine Reel.monoPlan_fits ?_ ?_
  · constructor
    · intro b i
      change Bool at i
      cases i <;> simp [swipe, Matrix.transvection]
    · intro b i j ne h'
      change Bool at i j
      cases i <;> cases j
      · contradiction
      · simp [swipe, Matrix.transvection] at h'
      · exact Nat.zero_lt_succ 0
      · contradiction
  · intro z
    change 0 ≤ temp t z.2 ∧ temp t z.2 ≤ _
    unfold temp
    split
    · exact ⟨h.warm.le,h.size⟩
    · exact ⟨le_rfl,h.warm.le.trans h.size⟩

private lemma cheap (h : Heat S k c s γ t u)
    {C : (reel S k c).Temp → ℝ}
    (bill : ∀ z ∈ Set.Icc (1/2:ℝ) (3/2), C (z • stove S k c t) = -(z * (2*u))) :
    (plan S k c t u).Lift s u C (u/2) := by
  have he := bill 1 ⟨by norm_num,by norm_num⟩
  rw [one_smul,one_mul] at he
  have hs : 0 ≤ stove S k c t := by
    intro z
    change 0 ≤ temp t _
    unfold temp; split
    · exact h.warm.le
    · exact le_rfl
  apply Reel.monoPlan_lift
  · simp only [he,sub_self,zero_add]
    gcongr
    · exact h.pos.le
    · exact h.cap
  · refine Reel.secants_of_exact (a := 1/2) h.pos.le ?_ (by norm_num)
      (add_nonneg hs (smul_nonneg (by norm_num) hs)) ?_ ?_ ?_
    · rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h.cap
    · simpa only [sub_smul, one_smul] using (smul_nonneg (by norm_num : (0:ℝ) ≤ 1 - 1/2) hs)
    · dsimp
      rw [he]
      have := bill (1+1/2) ⟨by norm_num,by norm_num⟩
      rw [add_smul, one_smul] at this
      rw [this]
      ring
    · dsimp
      rw [he]
      have := bill (1-1/2) ⟨by norm_num,by norm_num⟩
      rw [sub_smul, one_smul] at this
      rw [this]
      ring

private lemma pricey (h : Heat S k c s γ t u)
    {C : (reel S k c).Temp → ℝ}
    (bill : C ((1:ℝ) • stove S k c t) = 0) :
    (plan S k c t u).Bid s u C u := by
  have hc : 1 ≤ Rates.cap s := le_trans (by norm_num) h.cap
  refine ⟨1, zero_le_one, hc, ?_⟩
  change _ ≤ C ((1:ℝ) • stove S k c t) - 1 * -(2*u)
  rw [bill]
  linarith [div_le_self h.pos.le hc]

lemma Heat.allows (h : Heat S k c s γ t u)
    (w : Sheet.Swatch Bool (S.Idx none)) (x : Bool)
    (T : (reel S k c).Film S.chassis p)
    (charge : ∀ j : Short m, SplitBill s (depth s u) γ w x (fun v => T ⟨j,v⟩)) :
    (plan S k c t u).Allows m s u u (swatches S k c w) T
      (if x then 0 else u) (if x then u/2 else u) := by
  choose sheets valid ready bill using charge
  let paint : (reel S k c).Paint S.chassis p := fun z => sheets z.1 z.2
  have hp : paint.Presents s u (plan S k c t u) (swatches S k c w) T := by
    refine ⟨fun z => valid z.1 z.2, ?_, fun j => ready j⟩
    intro b
    change Sheet.Ready (sheets b) s 1 w
    constructor <;> intro i j ne h' <;> exact (h' (by simp [ne])).elim
  have cost (z : ℝ) (hz : z ∈ Set.Icc (1/2:ℝ) (3/2)) :
      paint.bill m (plan S k c t u).full (z • stove S k c t) =
        if x then -(z * (2*u)) else 0 := by
    have hz' : z*t ∈ Set.Ioo 0 (depth s u) :=
      ⟨mul_pos (lt_of_lt_of_le (by norm_num) hz.1) h.warm,
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hz.2 h.warm.le) h.twice⟩
    have stove_z : z • stove S k c t = stove S k c (z*t) := by
      funext a
      change z * temp t _ = temp (z*t) _
      unfold temp; split <;> simp
    have full : (plan S k c t u).full = (plan S k c t u).late := mul_one _
    rw [stove_z, full]
    change ∑ j : Short m, (reel S k c).wt m j *
      Sheet.bill (sheets j) swipe (temp (z*t)) = _
    simp_rw [fun j => bill j (z*t) hz']
    erw [← Finset.sum_mul]
    have he : ∑ j : Short m, (reel S k c).wt m j = ration S k.val c := wts ..
    rw [he]
    split
    · rw [← h.receipt]; ring
    · rw [mul_zero]
  cases x
  · exact ⟨Or.inr ⟨paint,hp,pricey h (cost 1 ⟨by norm_num,by norm_num⟩)⟩,
      Or.inl le_rfl⟩
  · exact ⟨Or.inl le_rfl, Or.inr ⟨paint,hp,cheap h cost⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hive
