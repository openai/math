module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Dial.Word
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Physical kicks

Exact commutator outside a tiny set. Hidden = grid of d coordinates,
marker = residue Word. Q dither rounds an active real to an algebraic
integer with bounded coordinates and is selected separately for each row.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open _root_.NumberField Finset
open scoped BigOperators Classical

abbrev Grid (d : ℕ) (G : ℕ+) := Fin d → ZMod G

def digits {d : ℕ} {G : ℕ+} (y : Grid d G) (j : Fin d) : ℝ := (y j).val

def failure (P : Prop) : ℝ := if P then 0 else 1

private lemma wrap (G : ℕ+) (y : ZMod G) (m : ℤ) :
    let a : ℝ := y.val
    let b : ℝ := (y + m).val
    failure (b = a + m) ≤
      (if m < 0 then b - (a + m) else a + m - b) / G := by
  intro a b
  have hG : (0:ℝ) < G := by positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have aG : a < G := by unfold a; exact_mod_cast y.val_lt
  have bG : b < G := by unfold b; exact_mod_cast (y + (m:ZMod G)).val_lt
  rw [le_div_iff₀ hG, failure]
  split
  · rename_i e; simp [e]
  rename_i ne
  have eq : ((y + (m:ZMod G)).val : ℤ) = ((y.val : ℤ) + m) % G := by
    simpa using (ZMod.val_intCast (n := (G:ℕ)) ((y.val : ℤ) + m))
  let k : ℤ := ((y.val : ℤ) + m) / G
  have e : b + G * k = a + m := by
    unfold a b
    exact_mod_cast (show ((y+(m:ZMod G)).val:ℤ) + G * k = _ by
      rw [eq]; exact Int.emod_add_mul_ediv ..)

  rcases lt_trichotomy k 0 with hk|hk|hk
  · have hk' : (k:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have l := mul_le_mul_of_nonneg_left hk' hG.le
    rw [ite_eq_left (by exact_mod_cast (show (m:ℝ) < 0 by linarith))]
    linarith
  · rw [hk] at e
    exfalso; exact ne (by simpa using e)
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have l := mul_le_mul_of_nonneg_left hk' hG.le
    rw [ite_eq_right (by exact_mod_cast (show ¬ (m:ℝ) < 0 by linarith))]
    linarith

lemma failure_nonneg (P) : 0 ≤ failure P := by unfold failure; split <;> norm_num

lemma grid_wrap {d : ℕ} (G : ℕ+) (m : Fin d → ℤ) :
    (𝔼 y : Grid d G, failure (∀ j,
      digits (y + (fun i => (m i : ZMod G))) j = digits y j + m j)) ≤
        ∑ j, |(m j : ℝ)| / G := by
  let v : Grid d G := fun i => m i
  let event (y : Grid d G) j := digits (y + v) j = digits y j + m j
  have h y : failure (∀ j, event y j) ≤ ∑ j, failure (event y j) := by
    rw [failure]; split
    · exact sum_nonneg (fun _ _ => failure_nonneg _)
    · rename_i bad
      obtain ⟨j,hj⟩ := not_forall.mp bad
      apply le_trans _ (single_le_sum (fun _ _ => failure_nonneg _) (mem_univ j))
      rw [failure,ite_eq_right hj]
  apply (expect_le_expect (fun y _ => h y)).trans
  rw [expect_sum_comm]
  apply sum_le_sum
  intro j _
  have cost y : failure (event y j) ≤ (if m j < 0 then
      digits (y+v) j - (digits y j + m j)
    else digits y j + m j - digits (y+v) j) / G := wrap ..
  apply (expect_le_expect (fun y _ => cost y)).trans
  rw [← expect_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have rot : (𝔼 y : Grid d G, digits (y+v) j) = 𝔼 y : Grid d G, digits y j :=
    Fintype.expect_equiv (Equiv.addRight v) _ _ (fun _ => rfl)
  split <;> rw [expect_sub_distrib, expect_add_distrib, rot, Fintype.expect_const] <;>
    linarith [le_abs_self (m j : ℝ), neg_le_abs (m j : ℝ)]

variable {E : Type} [Field E] [NumberField E]

def dialed {d : ℕ} {G : ℕ+} (W : ℝ) (α : Fin d → ℝ) (y : Grid d G) : ℝ :=
  (α ⬝ᵥ digits y) / W

structure Kick (θ : Dial E) (d n : ℕ) (G : ℕ+) where
  W : ℝ
  L : θ.Word n → 𝓞 E
  Q : (Fin d → ℝ) → ℝ → 𝓞 E

namespace Kick

variable {θ : Dial E} {d n : ℕ} {G : ℕ+} (k : Kick θ d n G)

def Stable (ε : ℝ) (α : Fin d → ℝ) (y : Grid d G) : Prop :=
  ∀ x : ℝ, ∀ z : 𝓞 E, θ.r.Box z (x - dialed k.W α y) ε ε →
    k.Q α x = k.Q α (dialed k.W α y) + z

structure Sound (C H B δ ε : ℝ) : Prop where
  origin : k.L 0 = 0
  lift (z) : θ.mark n (θ.int (k.L z)) = z
  small (z) : θ.r.Box (k.L z) 0 H B
  round α x : θ.r.Box (k.Q α x) x C C
  dither (α) : (𝔼 y, failure (k.Stable ε α y)) ≤ δ

theorem provide (θ : Dial E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d n G W, ∀ b : ℝ, 0 < b → ∀ F : ℕ+, ∀ ε : ℝ,
      0 ≤ ε → F * (2*ε) ≤ 1 → ∃ k : Kick θ d n G, k.W = W ∧
        k.Sound C (C * (Nat.card (θ.Word n) / b ^ θ.r.dim)) (C*b) (C/F) ε := by
  obtain ⟨A,a,hl⟩ := θ.lift
  obtain ⟨D,_,hd⟩ := θ.r.dither
  refine ⟨max A D, a.trans (le_max_left ..), ?_⟩
  intro d n G W b hb F ε he hFe
  have orig : θ.r.Box 0 0 (A * (Nat.card (θ.Word n) / b ^ θ.r.dim)) (A*b) := by
    have a' : 0 < A := zero_lt_one.trans_le a
    constructor
    · simp only [map_zero,sub_zero,abs_zero]; positivity
    · intro w _
      rw [map_zero]
      positivity
  have choose (z : θ.Word n) : ∃ y : 𝓞 E, θ.mark n (θ.int y) = z ∧
      θ.r.Box y 0 (A * (Nat.card (θ.Word n) / b ^ θ.r.dim)) (A*b) ∧
      (z = 0 → y = 0) := by
    by_cases hz : z = 0
    · exact ⟨0,by simp [hz],by simpa using orig,fun _ => rfl⟩
    · obtain ⟨x,xm,xs⟩ := hl n b hb z
      exact ⟨x,xm,xs,fun h => (hz h).elim⟩
  choose L lm ls o using choose
  obtain ⟨Q,round,safe⟩ := hd 1 1 (by norm_num) (by norm_num) (by simp) F ε he hFe
  simp only [mul_one] at round safe
  let k (i : Fin F) : Kick θ d n G := ⟨W, L, fun _ => Q i⟩
  have risk α y : (𝔼 i, failure ((k i).Stable ε α y)) ≤ max A D / F := by
    obtain ⟨s,hs,h⟩ := safe (dialed W α y)
    rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ∑ i : Fin F, if i ∈ s then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro i _
        by_cases hi : i ∈ s
        · simp only [ite_eq_left hi, failure]; split <;> norm_num
        · have : (k i).Stable ε α y := h i hi
          rw [failure, ite_eq_left this, ite_eq_right hi]
      _ = (s.card : ℝ) := by simp

      _ ≤ _ := hs.trans (le_max_right ..)
  have sel α : ∃ i, (𝔼 y, failure ((k i).Stable ε α y)) ≤ max A D / F := by
    have h : (𝔼 i, 𝔼 y, failure ((k i).Stable ε α y)) ≤ max A D / F := by
      rw [expect_comm]
      exact expect_le univ_nonempty (fun y _ => risk α y)
    obtain ⟨i,_,hi⟩ := exists_le_of_expect_le univ_nonempty h
    exact ⟨i,hi⟩
  choose i hi using sel
  refine ⟨⟨W,L,fun α => Q (i α)⟩,rfl,o _ rfl,lm,?_,?_,hi⟩
  · intro z
    apply (ls z).mono <;> exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  · intro α x
    exact (round (i α) x).mono (le_max_right ..) (le_max_right ..)

def row (α : Fin d → ℝ) (y : Grid d G) : θ.Word n :=
  θ.mark n (θ.int (k.Q α (dialed k.W α y)))

def val (z : θ.Word n) : ℝ := θ.r.σ (k.L z)

def step (β : Fin d → ℝ) (z : θ.Word n) (j : Fin d) : ℤ :=
  ⌊k.W * k.val z * β j⌋

def col (β : Fin d → ℝ) (z : θ.Word n) : Grid d G :=
  fun j => k.step β z j

private lemma abs_res (β z j) :
    |k.W * k.val z * β j - k.step β z j| ≤ 1 := by
  rw [step, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (k.W * k.val z * β j)]

variable {k} {α β : Fin d → ℝ} {C H B δ ε R : ℝ}

private lemma shift (hW : 0 < k.W) (ha : ∀ j, |α j| ≤ R)
    {y y' : Grid d G} {z} (h : ∀ j, digits y' j = digits y j + k.step β z j) :
    |(α ⬝ᵥ β) * k.val z - (dialed k.W α y' - dialed k.W α y)| ≤ d * R / k.W := by
  have e :
      (α ⬝ᵥ β) * k.val z - (dialed k.W α y' - dialed k.W α y) =
      (∑ j, α j * (k.W * k.val z * β j - k.step β z j)) / k.W := by
    rw [eq_div_iff hW.ne', dialed, dialed, ← sub_div, sub_mul, div_mul_cancel₀ _ hW.ne']
    simp only [dotProduct, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => by rw [h]; ring)

  rw [e, abs_div, abs_of_pos hW]
  apply div_le_div_of_nonneg_right _ hW.le
  apply (abs_sum_le_sum_abs ..).trans
  rw [show (d:ℝ) * R = ∑ _j : Fin d, R by simp]
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (k.abs_res ..)) (ha _)

/-- Average exact commutation up to shear. -/
theorem Sound.commute (s : k.Sound C H B δ ε) (hW : 0 < k.W)
    (hR : 0 ≤ R) (ha : ∀ j, |α j| ≤ R) (hb : ∀ j, |β j| ≤ R)
    (he' : R * B ≤ ε)
    {c : 𝓞 E} (hc : |θ.r.σ c - α ⬝ᵥ β| * H + d * R / k.W ≤ ε) (cs : θ.r.Small c R)
    (z : θ.Word n) :
    (𝔼 y, failure (k.row α (y + k.col β z) =
      k.row α y + θ.mark n (θ.int c) * z)) ≤
      δ + d * ((k.W * H * R + 1) / G) := by
  let y' (y : Grid d G) := y + k.col β z
  let fits y := ∀ j, digits (y' y) j = digits y j + k.step β z j
  let event y := k.row α (y' y) = k.row α y + θ.mark n (θ.int c) * z
  have ok y (hy : k.Stable ε α y) (fy : fits y) : event y := by
    have bounds : θ.r.Box ↑(c * k.L z)
        (dialed k.W α (y' y) - dialed k.W α y) ε ε := by
      constructor
      · push_cast; rw [map_mul]
        apply le_trans _ hc
        apply (abs_sub_le _ ((α ⬝ᵥ β) * k.val z) _).trans
        refine add_le_add ?_ (shift hW ha fy)
        unfold val
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using (s.small z).near) (abs_nonneg _)

      · intro w hw
        push_cast; rw [map_mul]
        exact (mul_le_mul (cs w hw) ((s.small z).small w hw) (w.val.nonneg _) hR).trans he'
    unfold event row
    rw [hy _ _ bounds, map_add, map_mul, map_add, map_mul, s.lift]
  have cost y : failure (event y) ≤ failure (k.Stable ε α y) + failure (fits y) := by
    by_cases h : k.Stable ε α y ∧ fits y
    · simp [failure,ok y h.1 h.2,h.1,h.2]
    unfold failure
    split_ifs <;> norm_num
    exact h ⟨by assumption, by assumption⟩
  apply (expect_le_expect (fun y _ => cost y)).trans
  rw [expect_add_distrib]
  apply add_le_add (s.dither α)
  apply (grid_wrap G (k.step β z)).trans
  apply le_trans (b := ∑ _j : Fin d, (k.W * H * R + 1) / G) _ (by simp)
  apply sum_le_sum
  intro j _
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hv : |k.val z| ≤ H := by simpa [val] using (s.small z).near
  have ab : |k.W * k.val z * β j| ≤ k.W * H * R := by
    rw [abs_mul, abs_mul, abs_of_pos hW]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hv hW.le) (hb _)
      (abs_nonneg _) (mul_nonneg hW.le ((abs_nonneg _).trans hv))
  have tri := abs_sub (k.W * k.val z * β j) (k.W * k.val z * β j - k.step β z j)
  rw [sub_sub_cancel] at tri
  exact tri.trans (add_le_add ab (k.abs_res ..))

end Kick

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
