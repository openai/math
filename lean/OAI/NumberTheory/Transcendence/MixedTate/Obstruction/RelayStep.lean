module

public import OAI.NumberTheory.Transcendence.Tensor.Price
import OAI.NumberTheory.Transcendence.Tensor.Price.Basic
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay

open Tensor

noncomputable section

namespace Single

@[expose] public section

abbrev Gate (I A : Type) := ((I × I) × (A × A)) → ℤ

variable {I A : Type}

def idGate (I A : Type) : Gate I A :=
  tmul (wire I ℤ) (wire A ℤ)

def Gap (u : Bool → Plane) := dist (u false) (u true)

def Price (T : Gate I A) (u : Bool → Plane) (x y : Plane) (w : ℝ) : Prop :=
  TP ((Layout.wire x y I).prod (Layout.wire (u false) (u true) A))
    (fun z => (T z : ℂ)) (Gap u * bits A + w)

def signed : Bool → ℝ → ℝ
  | false => (-·)
  | true => id

def Mass [Fintype A] (T : Gate I A) (r : ℝ) : Prop :=
  ∀ i j a, ∑ b, ‖(T ((i, j), (b, a)) : ℂ)‖ ≤ r

structure Split (I A : Type) [Fintype A] (c : ℝ) where
  T : Bool → Gate I A
  sum : ∑ e, T e = idGate I A
  mass : ∀ e, Mass (T e) 1
  price : ∀ e (u : Bool → Plane) (z : Plane),
    dist (u e) z + dist (u (!e)) z = Gap u →
    Price (T e) u (u e) z (dist (u e) z * (signed e c + 1))

end

/-! ## Routing rule

A summand factors through an alphabet R depending on transfer direction e.
From the endpoint opposite e to the output site, use the full wire alphabet A.
From e to the output use R. Thus we pay the excess bits(R) - bits(A)
times the distance from e to the output.
-/

variable {I A : Type}

def slot (e : Bool) (pair : A × A) : A := if e then pair.2 else pair.1

theorem route [Finite I] [Finite A] (T : Gate I A) (e : Bool) (R : Type)
    [Fintype R] (F G : I → A → R → ℤ)
    (fac : ∀ i j pair, T ((i, j), pair) = ∑ r, F i (slot e pair) r * G j (slot (!e) pair) r)
    {t : ℝ} (h : bits R ≤ bits A + t)
    (u : Bool → Plane) (z : Plane)
    (hz : dist (u e) z + dist (u (!e)) z = Gap u) :
    Price T u (u e) z (dist (u e) z * t) := by
  let L := (Layout.wire (u e) z I).prod (Layout.wire (u false) (u true) A)
  let M := L.prod (Layout.wire (u e) z R)
  have left : M.At (u e) (fun x => (F x.1.1.1 (slot e x.1.2) x.2.1 : ℂ)) := by
    intro x y h; dsimp
    rw [h.1.1.1 rfl, h.2.1 rfl]
    congr 2
    cases e
    · exact h.1.2.1 rfl
    · exact h.1.2.2 rfl
  have right : (M.prod (Layout.atom z A)).At z
      (fun x => (G x.1.1.1.2 x.2 x.1.2.2 : ℂ)) := by
    intro x y h; dsimp
    rw [h.1.1.1.2 rfl, h.2 rfl, h.1.2.2 rfl]
  have getSlot : M.At (u (!e)) (fun x => slot (!e) x.1.2) := by
    intro x y h
    cases e
    · exact h.1.2.2 rfl
    · exact h.1.2.1 rfl
  refine ((left.tp.mul (right.tp.send getSlot)).trace.mono ?_).congr ?_
  · rw [← hz]
    linarith only [mul_le_mul_of_nonneg_left h (dist_nonneg (x := u e) (y := z))]
  · rintro ⟨⟨i, j⟩, p⟩
    simp [fac]

/-! ## The occupancy slice

For N modes (including the relay alphabet as modes), catalyst states encode
m-subsets plus some padding. Split into creation then annihilation, and
annihilation then creation; build the two kernels as Gram products of
rows. They price in opposite directions.
-/

open Shared.SpectralBooks.Fermion

variable {N m : ℕ}

abbrev Level (N m : ℕ) := {s : FockState N // s.val.card = m}

def jump (m : ℕ) : Bool → ℕ
  | true => m + 1
  | false => m - 1

def orb : Bool → Fin N → Matrix (FockState N) (FockState N) ℤ
  | true => annihilation ℤ
  | false => creation ℤ

theorem orb_support (e : Bool) (i : Fin N) (s : Level N m) (r : FockState N)
    (h : orb e i s.val r ≠ 0) :
    r.val.card = jump m e := by
  cases e
  · rw [orb, creation_apply] at h
    split_ifs at h with hi he <;> try contradiction
    subst r
    conv_rhs => rw [jump, ← s.property]
    exact Finset.card_erase_of_mem hi
  · rw [orb, annihilation_apply] at h
    split_ifs at h with hi he <;> try contradiction
    subst r
    conv_rhs => rw [jump, ← s.property]
    exact Finset.card_insert_of_notMem hi

theorem row (e : Bool) (i : Fin N) (s : FockState N) :
    ∑ r, ‖(orb e i s r : ℂ)‖ ≤ 1 := by
  cases e <;> by_cases h : i.val ∈ s.val <;>
    simp [orb, creation_apply, annihilation_apply, h, wedgeSign, apply_ite (‖·‖)]

-- Order: output state at endpoint true, input state at false.
def action : Bool → Fin N → Fin N → Matrix (FockState N) (FockState N) ℤ
  | true, i, j => annihilation ℤ i * creation ℤ j
  | false, i, j => creation ℤ j * annihilation ℤ i

theorem action_row (e : Bool) (i j : Fin N) (s : FockState N) :
    ∑ t, ‖(action e i j s t : ℂ)‖ ≤ 1 := by
  suffices ∀ a b : Bool, ∀ i j : Fin N,
      ∑ t, ‖((orb a i * orb b j) s t : ℂ)‖ ≤ 1 from
    match e with
    | true => this true false i j
    | false => this false true j i
  intro a b i j
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  apply (Finset.sum_le_sum fun _ _ => norm_sum_le ..).trans
  simp only [norm_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  refine le_trans ?_ (row a i s)
  exact Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (norm_nonneg _) (row b j _)

section Cartridge
variable {k : ℕ} (emb : I ↪ Fin N) (code : A ↪ Level N m × Fin k)

def cartridge (e : Bool) : Gate I A :=
  fun ⟨⟨i, j⟩, a, b⟩ =>
    if (code a).2 = (code b).2 then
      action e (emb i) (emb j) (code b).1.val (code a).1.val
    else 0

theorem cartridge_sum :
    ∑ e, cartridge emb code e = idGate I A := by
  classical
  funext ⟨⟨i, j⟩, a, b⟩
  simp only [Fintype.sum_bool, Pi.add_apply, cartridge, idGate, tmul_apply, wire]
  split
  next h =>
    rw [← Matrix.add_apply, action, action, annihilation_mul_creation]
    have eq : (code b).1.val = (code a).1.val ↔ a = b :=
      ⟨fun e => code.injective (Prod.ext (Subtype.ext e.symm) h), by rintro rfl; rfl⟩
    by_cases hi : i = j <;> simp [hi, Matrix.one_apply]
    exact if_congr eq rfl rfl
  next h =>
    have ne : a ≠ b := mt (congrArg fun x => (code x).2) h
    simp [ne]

theorem cartridge_mass [Fintype A] (e : Bool) : Mass (cartridge emb code e) 1 := by
  intro i j b
  simp only [cartridge, Int.cast_ite, apply_ite (‖·‖), Int.cast_zero, norm_zero,
    ← Finset.sum_filter]
  apply le_trans _ (action_row e (emb i) (emb j) (code b).1.val)
  let X : Finset A := Finset.univ.filter fun a => (code a).2 = (code b).2
  have inj : Set.InjOn (fun a => (code a).1.val) ↑X := by
    intro a ha d hd eq
    have ha' := (Finset.mem_filter.mp (show a ∈ X from ha)).2
    have hd' := (Finset.mem_filter.mp (show d ∈ X from hd)).2
    exact code.injective (Prod.ext (Subtype.ext eq) (ha'.trans hd'.symm))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (X.image fun a => (code a).1.val)) fun _ _ _ => norm_nonneg _)
  rw [Finset.sum_image inj]

def port (e : Bool) (i : I) (a : A) (r : Level N (jump m e) × Fin k) : ℤ :=
  if (code a).2 = r.2 then orb e (emb i) (code a).1.val r.1.val else 0

theorem action_fac (e : Bool) (i j : I) (pair : A × A) :
    action e (emb i) (emb j) (code pair.2).1.val (code pair.1).1.val =
      ∑ r : Level N (jump m e),
        orb e (emb i) (code (slot e pair)).1.val r.val *
        orb e (emb j) (code (slot (!e) pair)).1.val r.val := by
  let f (r : FockState N) :=
    orb e (emb i) (code (slot e pair)).1.val r *
      orb e (emb j) (code (slot (!e) pair)).1.val r
  trans ∑ r, f r
  · cases e <;> rw [action, Matrix.mul_apply]
    · exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    · rfl
  rw [← Fintype.sum_subtype_add_sum_subtype (fun r => r.val.card = jump m e)]
  rw [show (∑ r : {r : FockState N // ¬ r.val.card = jump m e}, f r.val) = 0 from ?_, add_zero]
  apply Finset.sum_eq_zero
  intro r _
  exact mul_eq_zero_of_left (by
    by_contra h
    exact r.property (orb_support _ _ _ _ h)) _

theorem cartridge_fac (e : Bool) (i j : I) (pair : A × A) :
    cartridge emb code e ((i, j), pair) =
      ∑ r, port emb code e i (slot e pair) r * port emb code e j (slot (!e) pair) r := by
  simp only [cartridge, Fintype.sum_prod_type, port, ite_mul, mul_ite, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have eq : (code (slot (!e) pair)).2 = (code (slot e pair)).2 ↔
      (code pair.1).2 = (code pair.2).2 := by
    cases e
    · exact eq_comm
    · rfl
  split
  next h =>
    simpa only [ite_eq_left (eq.mpr h).symm] using action_fac emb code e i j pair
  next h =>
    simp only [ite_eq_right (Ne.symm (mt eq.mp h)), Finset.sum_const_zero]

include emb code in
theorem split_core [Fintype A] [Finite I] {c : ℝ}
    (budget : ∀ e, bits (Level N (jump m e) × Fin k) ≤ bits A + (signed e c + 1)) :
    Nonempty (Split I A c) := by
  refine ⟨⟨cartridge emb code, cartridge_sum .., cartridge_mass emb code, fun e => ?_⟩⟩
  exact route _ e _ _ _ (cartridge_fac emb code e) (budget e)

end Cartridge

/-! ## Tuning occupancy by maximizing bits - bid × occupancy -/

open Finset in
theorem level_card (N m : ℕ) : Fintype.card (Level N m) = N.choose m := by
  let e : Level N m ≃ ↥((range N).powersetCard m) :=
    { toFun := fun s => ⟨s.val.val, mem_powersetCard.mpr
        ⟨mem_powerset.mp s.val.property, s.property⟩⟩
      invFun := fun t => ⟨⟨t.val, mem_powerset.mpr (mem_powersetCard.mp t.property).1⟩,
        (mem_powersetCard.mp t.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_range]

theorem level_max (hp : 0 < N) {c : ℝ} (hc : |c| < Real.logb 2 N) :
    ∃ m ≤ N, ∀ e, jump m e ≤ N ∧
      bits (Level N (jump m e)) ≤ bits (Level N m) + signed e c := by
  obtain ⟨m, hm, max⟩ := Finset.exists_max_image (Finset.range (N + 1))
    (fun i => bits (Level N i) - i * c) (by simp)
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hm max
  obtain ⟨cmin, cmax⟩ := abs_lt.mp hc
  have pos : 0 < m := by
    by_contra! h
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    have := max 1 hp
    simp [bits_eq, level_card] at this
    linarith only [this, cmax]
  have small : m < N := by
    by_contra! h
    have := max (N - 1) (by omega)
    rw [le_antisymm hm h] at this
    simp [bits_eq, level_card, Nat.choose_symm (show 1 ≤ N from hp),
      Nat.cast_sub (show 1 ≤ N from hp)] at this
    linarith only [this, cmin]
  refine ⟨m, hm, fun e => ?_⟩
  have ok : jump m e ≤ N := by cases e <;> simp [jump] <;> omega
  refine ⟨ok, ?_⟩
  have h := max _ ok
  cases e <;> simp only [jump, signed, id_eq, Nat.cast_add,
    Nat.cast_sub (show 1 ≤ m from pos), Nat.cast_one] at h ⊢ <;> linarith only [h]

theorem level_ne (h : m ≤ N) : Nonempty (Level N m) :=
  Fintype.card_pos_iff.mp (level_card N m ▸ Nat.choose_pos h)

theorem split_max [Fintype A] [Finite I] (emb : I ↪ Fin N)
    (ha : Fintype.card A = 2 ^ N) (hp : 0 < N)
    {c : ℝ} (hc : |c| < Real.logb 2 N) :
    Nonempty (Split I A c) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by rw [ha]; positivity)
  obtain ⟨m, hm, h⟩ := level_max hp hc
  -- Use enough copies of the level to encode a catalyst symbol.
  let k := (2 ^ N)/(N.choose m) + 1
  have : Nonempty (Level N m) := level_ne hm
  have : Nonempty (Fin k) := ⟨⟨0, Nat.succ_pos _⟩⟩
  have ⟨le, ge⟩ :
      Fintype.card A ≤ Fintype.card (Level N m × Fin k) ∧
      Fintype.card (Level N m × Fin k) ≤ Fintype.card A * 2 := by
    rw [ha, Fintype.card_prod, level_card, Fintype.card_fin]
    dsimp [k]
    rw [mul_add, mul_one]
    have := Nat.choose_le_two_pow N m
    have := Nat.div_add_mod (2 ^ N) (N.choose m)
    have := Nat.mod_lt (2 ^ N) (Nat.choose_pos hm)
    omega
  have ge' : bits (Level N m × Fin k) ≤ bits A + 1 := by
    rw [bits_le_iff, Real.rpow_add (by norm_num), rpow_bits, Real.rpow_one]
    exact_mod_cast ge
  rw [bits_prod] at ge'

  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le le
  refine split_core emb code fun e => ?_
  have : Nonempty (Level N (jump m e)) := level_ne (h e).1
  rw [bits_prod]
  linarith only [ge', (h e).2]

/-- One split, with catalyst alphabet chosen before the bid. -/
public theorem exists_split (I : Type) [Fintype I] (p : ℕ) (hp : Fintype.card I = 2 ^ p) :
    ∃ (A : Type) (_ : Fintype A) (_ : AddCommGroup A), (∀ a : A, a + a = 0) ∧
      ∀ c : ℝ, |c| ≤ p → Nonempty (Split I A c) := by
  let N := 2 ^ (p + 1)
  obtain ⟨emb⟩ : Nonempty (I ↪ Fin N) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [hp, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ p)
  refine ⟨Fin N → ZMod 2, inferInstance, inferInstance, fun a => ?_, fun c hc => ?_⟩
  · funext i
    exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
  · apply split_max emb
    · simp
    · dsimp [N]; positivity
    · apply hc.trans_lt
      norm_num [N, Real.logb_pow]

end Single
end
end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay
