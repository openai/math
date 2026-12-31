module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Bands
public import OAI.NumberTheory.Langlands.LatticeModifications.Basis
import Mathlib.Algebra.BigOperators.Fin

/-!
# Bands of a ledger

Counts per color: scalar bands, minus one if the represented weight
is +1, plus one if it is −1, at the clock where this color uses the
path vertex. This prescription always has nonnegative multiplicities.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open ArithmeticShtukas.Pulse

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F}

def Part.sign : Part → ℤ
  | .std => 1
  | .dual => -1
  | .triv => 0
  | .extra => 0

def weight (S : FieldSetup F) (c : Cochar S.n S.Emb) (a : S.Main) : ℤ :=
  a.1.sign * c (S.idxEmb a.2.2) a.2.1

/-- Would this part read time t₃ instead of t₁? -/
def Part.late : Part → Bool → Bool
  | .std => id
  | .dual => (!·)
  | .triv => id
  | .extra => id

lemma weight_bounds {s : Step S.n S.Emb} {c : Cochar S.n S.Emb} (h : s.Matches c)
    (a : S.Main) :
    if a.1.late s.down then 0 ≤ S.weight c a ∧ S.weight c a ≤ 1
    else -1 ≤ S.weight c a ∧ S.weight c a ≤ 0 := by
  obtain ⟨_, j, rfl⟩ := h
  unfold weight Step.here
  cases a.1 <;> cases s.down <;> simp [Part.late, Part.sign] <;> split <;> decide

def Dial.stamp (d : S.Dial) (i : S.Leg) : Fin 4 → ℝ :=
  ![d.t₁ i, d.t₂ i, d.t₃ i, d.extra (.inl i)]

def Dial.read (d : S.Dial) (step : S.Leg → Step S.n S.Emb) (w : Part) (i : S.Leg) : ℝ :=
  if w.late (step i).down then d.t₃ i else d.t₁ i

variable {J : Type}

namespace Ledger

open Algebra.Langlands

variable (L : S.Ledger J) (d : S.Dial)

def howMany (a : S.Main) (i : S.Leg) : Fin 4 → ℕ :=
  let w := S.weight (L.η i) a
  ![(-w).toNat, 1, 1 - w.toNat, d.power (.inl i)]

/-- The copies, with color, leg and timing stage. -/
abbrev Strip := (a : S.Main) × (i : S.Leg) × (s : Fin 4) × Fin (L.howMany d a i s)

/-- Unfolded bands, in recut coordinates. -/
def bands (j : ℝ) : Bands S.Main (L.Strip d) J where
  color u := u.1
  block u := L.packet u.2.1
  lo _ := shutter - j
  hi u := d.stamp u.2.1 u.2.2.1 - j

variable {L} {B : Finset Nat.Primes}

lemma sum_howMany (h : L.OK B) (a : S.Main) (i : S.Leg) (f : ℝ → ℤ) :
    (∑ s, (L.howMany d a i s : ℤ) * f (d.stamp i s)) =
      f (d.t₂ i) + f (d.t₃ i) + d.power (.inl i) * f (d.extra (.inl i)) -
      S.weight (L.η i) a * f (d.read L.step a.1 i) := by
  have hw := weight_bounds (h.steps i) a
  rw [Fin.sum_univ_four]
  simp only [howMany, Dial.stamp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Dial.read]
  generalize S.weight (L.η i) a = w at *
  split at hw <;> rename_i he <;> simp [he] <;> rcases hw with ⟨h1,h2⟩ <;>
    interval_cases w <;> norm_num <;> ring

lemma sum_strip (h : L.OK B) (a : S.Main) (f : S.Leg → ℝ → ℤ) :
    (∑ u : L.Strip d, if u.1 = a then f u.2.1 (d.stamp u.2.1 u.2.2.1) else 0) =
      ∑ i, (f i (d.t₂ i) + f i (d.t₃ i) + d.power (.inl i) * f i (d.extra (.inl i)) -
        S.weight (L.η i) a * f i (d.read L.step a.1 i)) := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single a]
  · simp only [ite_true, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => sum_howMany d h a i (f i)
  intro b hb
  simp [hb]


set_option backward.isDefEq.respectTransparency.types false in
open Classical in
lemma mult (h : L.OK B) (j) (k : J) (a : S.Main) :
    ((L.bands d j).mult k a : ℤ) =
      ∑ i, if L.packet i = some k then d.total i - S.weight (L.η i) a else 0 := by
  simp only [Bands.mult, bands, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ite_and]
  rw [sum_strip d h a (fun i _ => if L.packet i = some k then 1 else 0)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Dial.total, Nat.cast_add, Nat.cast_ofNat]
  split <;> ring


lemma pow_sum {G I : Type} [CommGroup G] (x : G) (s : Finset I) (f : I → ℤ) :
    x ^ ∑ i ∈ s, f i = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction_on <;> simp_all [zpow_add]
/-- Assemble a character with packet multiplicities. -/
lemma prod_mult [Fintype J] (h : L.OK B) (j) (a : S.Main)
    {G : Type} [CommGroup G] (x : J → G) :
    (∏ k, x k ^ (L.bands d j).mult k a) =
      ∏ i, L.assign 1 x i ^ (d.total i - S.weight (L.η i) a) := by
  classical
  calc
    _ = ∏ k, ∏ i,
        x k ^ (if L.packet i = some k then d.total i - S.weight (L.η i) a else 0) := by
      apply Finset.prod_congr rfl
      intro k _
      rw [←zpow_natCast, mult d h, pow_sum]
    _ = _ := by
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro i _
      unfold assign
      cases L.packet i with
      | none => simp
      | some k =>
        rw [Fintype.prod_eq_single k]
        · simp
        · intro l hne
          simp [Ne.symm hne]


lemma bands_good (h : L.OK B) (hs : L.Static d) (j) : (L.bands d j).Good where
  static := by
    rintro ⟨a,i,q,c⟩ (hi : L.packet i = none)
    change shutter - j ≤ d.stamp i q - j
    rw [sub_le_sub_iff_right]
    fin_cases q
    · exact hs.t₁ i hi
    · exact hs.t₂ i hi
    · exact hs.t₃ i hi
    · exact hs.extra i hi c.pos
  pos k a := by
    classical
    obtain ⟨i,hi⟩ := h.used k
    let u : L.Strip d := ⟨a, i, 1, ⟨0, Nat.zero_lt_one⟩⟩
    unfold Bands.mult
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨u, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left ⟨rfl,hi⟩]
    exact Nat.zero_lt_one

lemma weight_shift (η : Cochar S.n S.Emb) (θ : Gal(S.E/ℚ)) (a : S.Main) :
    S.weight η ((S.colorPerm θ)⁻¹ a) = S.weight (Tori.shift (algPerm F θ) η) a := by
  rw [←map_inv, S.colorPerm_apply]
  simp [weight, Tori.shift_apply, idxEmb_rowPerm]

set_option backward.isDefEq.respectTransparency.types false in
lemma weight_zero (h : L.OK B) (a : S.Main) : ∑ i, S.weight (L.η i) a = 0 := by
  simp [weight, ←Finset.mul_sum, ←Finset.sum_apply, h.zero]

end Ledger

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
