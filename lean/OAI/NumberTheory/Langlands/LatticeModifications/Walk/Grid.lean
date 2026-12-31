module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.GridAPI
public import OAI.NumberTheory.Langlands.SignExtraction
import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid.GridMotion
import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Selection
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Multiplexed grid

Final gate bookkeeping to give PointerGrid, from SignAPI.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid

open InformationTheory.Langlands
open NFlag Filter

-- Sign addressing
abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Axis (u : ℕ) := Option (Fin (2^u - 1))
abbrev Slots (m u : ℕ) := Law.Slots (Axis u) m

-- Table depth and drop loss.
def depth (m : ℕ) := 4 * Nat.log 2 m
def charge (B m : ℕ) := B * (depth m + 2)

variable {B m p D u : ℕ}

set_option backward.isDefEq.respectTransparency.types false in
lemma layout_exists (R : Type) [Fintype R] (h : Nat.card R = 2 ^ bits m u) :
    ∃ e : Bits m × R ≃ Slots m u, ∀ i, (e.symm i).1 = i none := by
  let f : R ≃ (Fin (2^u - 1) → Bits m) :=
    Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, h]; simp [bits,Bits,pow_mul])
  exact ⟨((Equiv.refl _).prodCongr f).trans (Equiv.piOptionEquivProd (β := fun _ => Bits m)).symm, fun _ => rfl⟩

abbrev Book (m u : ℕ) := KraftBook (Matrix (Slots m u) (Slots m u) ℚ)

def Strong (B D : ℕ) (b : Book m u) : Prop :=
  ∀ (C : Ac.{0}) [Abel C] [Measured C] [QLinear C] {P : C} {n : ℕ}
    (H : NFlag n (Sb (copies (Slots m u) P))),
    (bits m u : ℝ) ≤ B * (H.switchRms + 2 * D)^2 →
    b.All (fun M k => H.MatLoss M (B * (depth m + (1 + k) + 1))) →
    ∃ y : Bits m, 2 * (charge B m + 100 : ℝ) * len C (copies (Slots m u) P) ≤
      H.d1 (H.along ((MatIso.character (fun i : Slots m u => i none) y).iso P))

open Real in
lemma choose_size (B N : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ m, N ≤ m ∧ 1 ≤ Nat.log 2 m ∧ m^4 ≤ 2 ^ depth m ∧
      A * (2 * (charge B m + 100 : ℝ)) ≤ √(m / log m) := by
  have sm := eventually_poly_le ((2 * A * (4 * B + 100))^2 * log 2) 3 (δ := 1) zero_lt_one
  obtain ⟨p, est, hp, big⟩ := (sm.and ((eventually_ge_atTop 1).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).eventually
      (eventually_ge_atTop N)))).exists
  have lp : Nat.log 2 (2^p) = p := Nat.log_pow (by decide) p
  refine ⟨2^p, big, by omega, ?_, le_sqrt_of_sq_le ?_⟩
  · rw [depth, lp, Nat.mul_comm, pow_mul]
  rw [charge, depth, lp]
  push_cast
  have lp2 : 0 < log 2 := log_pos (by norm_num)
  have p0 : 0 < p := hp
  rw [log_pow, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (A * (2 * ((4 * B + 100) * (p + 1))))^2 * (((p:ℝ)+1) * log 2) := by
      gcongr
      · linarith
      · linarith
    _ ≤ _ := by linarith only [est]

lemma large_reservoir (B D : ℕ) (hm : 0 < m) :
    ∀ᶠ u in atTop, ∀ X : ℝ, (bits m u : ℝ) ≤ B * (X + 2 * D)^2 →
      (m : ℝ) * 2^u ≤ (8 * B : ℝ) * X^2 := by
  filter_upwards [ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (2 * (m + 8 * B * (D:ℝ)^2))) ] with u hu
  intro X h
  rw [bits, Nat.cast_mul, Nat.cast_sub (one_le_pow₀ (by decide)), Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one] at h
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [mul_nonneg (Nat.cast_nonneg B) (sq_nonneg (X - 2 * D)),
    mul_nonneg (Nat.cast_nonneg B) (sq_nonneg X),
    mul_nonneg (sub_nonneg.mpr hp) (show (0:ℝ) ≤ 2^u by positivity)]

lemma strong_exists [Law.SignAPI.{0}] (B : ℕ) :
    ∃ m, 1000 * (B+1) ≤ m ∧ m^4 ≤ 2 ^ depth m ∧
      ∀ D, ∀ᶠ u in atTop, ∃ b : Book m u, Strong B D b := by
  obtain ⟨A,hA,N,s⟩ := Law.SignAPI.bound.{0} (8*B)
  obtain ⟨m,big,l,t,gap⟩ := choose_size B (1000*(B+1)+N) A hA
  refine ⟨m, by omega, t, fun D => ?_⟩
  filter_upwards [large_reservoir (m:=m) B D (by omega)] with u hu
  have card : Fintype.card (Axis u) = 2^u := by
    simp [Axis,Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^u by exact one_le_pow₀ (by decide))]
  obtain ⟨b, hb⟩ := s m (by omega) (Axis u) u card none
  refine ⟨b,?_⟩
  intro C _ _ _ P n H high cost
  suffices hh : 2 * (charge B m + 100 : ℝ) * len C (copies (Slots m u) P) ≤
      H.avgSign (fun x => x none) by
    obtain ⟨y,_,k⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hh
    exact ⟨y,k⟩
  apply le_of_mul_le_mul_left _ hA
  apply le_trans _ (hb C H ?_ ?_)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right gap ((len C).nonneg _)
  · intro i
    apply Loss.mono (cost i)
    rw [mul_comm 8, mul_assoc]
    apply Nat.mul_le_mul_left
    unfold depth
    omega
  · push_cast
    exact hu _ high

variable {Λ Y : Type} [CommRing Λ] [Algebra ℚ Λ] [Fintype Y] [DecidableEq Y]
    {s : Y → Λˣ}

section
variable {d t} (A : PolyBasis (Bits m) s d t)

def alphabet : Set Λ := Set.range (fun v : Y × Y × Y × Y =>
  A.V.val v.1 v.2.1 * (A.V⁻¹).val v.2.2.1 v.2.2.2)

variable {R : Type} [Fintype R] [DecidableEq R]

set_option backward.isDefEq.respectTransparency.types false in
lemma span {T : Set Λ} (h : alphabet A ⊆ T)
    (M : Matrix (Y × R) (Y × R) Λ)
    (hM : ∀ i j, ∃ q : ℚ, M i j = algebraMap ℚ Λ q)
    (i j) :
    changeBy (A.unit R) M i j ∈ Submodule.span ℚ T := by
  rw [changeBy_apply, Matrix.mul_apply]
  apply Submodule.sum_mem
  intro k _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Submodule.sum_mem
  intro l _
  obtain ⟨q,hq⟩ := hM l k
  rw [hq, mul_comm _ (algebraMap ℚ Λ q), mul_assoc, ← Algebra.smul_def]
  apply Submodule.smul_mem
  rw [PolyBasis.unit, unitMap_inv, unitMap_val, unitMap_val]
  simp only [wide, amp_apply, Equiv.refl_apply]
  split_ifs
  · exact Submodule.subset_span (h ⟨(i.1,l.1,k.1,j.1),rfl⟩)
  all_goals simp
end

abbrev L (p : ℕ) := Fin (2^p)
abbrev J (m : ℕ) := Fin (m^4)

def index (l : L p) (j : J m) := l.val * m^4 + j.val
def r (l : L p) (j : J m) := radius m (index l j)
def read (p i : ℕ) : L p :=
  ⟨(i-2^p) % 2^p, Nat.mod_lt _ (by positivity)⟩

lemma read_eq (l : L p) : read p (2^p+l.val) = l := by
  ext; simp [read, Nat.mod_eq_of_lt l.isLt]

abbrev Family (m p : ℕ) (s : Y → Λˣ) :=
  ∀ (l : L p) (j : J m), PolyBasis (Bits m) s (2 * r l j) (blockEnd m (index l j))

set_option backward.isDefEq.respectTransparency.types false in
omit [Algebra ℚ Λ] in
lemma family_exists (hs : ∀ x y, x ≠ y → IsUnit ((s x : Λ) - (s y : Λ)))
    (card : Nat.card Y = 2 ^ spanN m p) : Nonempty (Family m p s) := by
  refine ⟨fun l j => Classical.choice (basis_exists hs ?_ ?_)⟩
  · simp [r, Bits, blockEnd]
  · have f : index l j < 2^p * m^4 := by
      unfold index
      nlinarith only [j.isLt, Nat.mul_le_mul_right (m^4) l.isLt]
    rw [← Nat.card_eq_fintype_card, card, blockEnd_eq, spanN]
    apply pow_dvd_pow
    rw [mul_assoc (m+2) (m^4), mul_comm (m^4)]
    exact Nat.mul_le_mul_left _ f

variable (A : Family m p s)
    {R : Type} [Fintype R] [DecidableEq R]
    (e : Bits m × R ≃ Slots m u)
    (b : Book m u)
    (tab : Fintype.card (J m) ≤ 2 ^ depth m)

def outerGate (j : J m) (M : Matrix (Slots m u) (Slots m u) ℚ) (i : ℕ) :=
  (A (read p i) j).outer e (M.map (algebraMap ℚ Λ))
def dropGate (R : Type) [Fintype R] [DecidableEq R] (j : J m) (i : ℕ) :=
  (A (read p i) j).deg R (dropDeg Λ _ (r (read p i) j))

include tab in
def book : KraftBook (ℕ → Matrix (Y × R) (Y × R) Λ) :=
  KraftBook.table (depth m) tab fun j =>
    (KraftBook.one (dropGate A R j)).pair (b.map (outerGate A e j))

set_option backward.isDefEq.respectTransparency.types false in
lemma book_alphabet {T : Set Λ} (h : ∀ l j, alphabet (A l j) ⊆ T) :
    (book A e b tab).All (fun g _ => ∀ i j k, g i j k ∈ Submodule.span ℚ T) := by
  rintro ⟨j,q,k⟩ i x y
  cases q
  · change dropGate A R j i x y ∈ _
    rw [dropGate, PolyBasis.deg_mul]
    apply span _ (h _ _)
    intro v w
    simp only [wide, amp_apply, dropDeg, Matrix.of_apply]
    split_ifs
    · exact ⟨1, by simp⟩
    all_goals exact ⟨0, by simp⟩
  · change outerGate A e j (b.gate k) i x y ∈ _
    rw [outerGate, PolyBasis.outer, RingHom.comp_apply]
    apply span _ (h _ _)
    intro v w
    rw [amp_apply]
    split
    · exact ⟨_,rfl⟩
    · exact ⟨0, by simp⟩

variable (he : ∀ i, (e.symm i).1 = i none) (hb : Strong B D b)
include he hb

lemma book_slit [Nonempty Y] (l : L p) (j : J m)
    {C : Ac.{0}} [Abel C] [Measured C] [QLinear C] {W : C} {φ : Λ →+* Mor W W}
    {n} {F : NFlag n (Sb (copies (Y × R) W))} {Z : NFlag n (Sb (copies R W))}
    (leaf : Leaf φ B D m u (2^p+l.val) (book A e b tab) F Z) :
    ∃ U a, SlitAt (shift φ s).sub usualRank F.state
      (r l j) (blockEnd m (index l j)) U a := by
  have costs := leaf.gate
  unfold book at costs
  have drop := (costs.table j).left.one
  have outer := (costs.table j).right.map
  refine ⟨_,_,(A l j).slit φ e rfl (a := charge B m) leaf.invH leaf.invZ ?_
    leaf.forward leaf.backward ?_⟩
  · dsimp only [dropGate] at drop
    rw [read_eq] at drop
    exact drop
  intro P H high loss
  have speed := leaf.lower.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ Z.switchRms_nonneg high 2) (by positivity))
  obtain ⟨y,big⟩ := hb C H speed (fun i => loss _ _ (by
    have c := outer i
    dsimp only [outerGate] at c
    rw [read_eq] at c
    exact c))
  refine ⟨_, Walsh.chi y, ?_, big⟩
  rw [MatIso.mat_character]
  simp only [he]

lemma book_works [Nonempty Y] [Nonempty R] (mhuge : 1000 * (B+1) ≤ m) :
    Works B D m p u s (book A e b tab) := by
  intro C _ _ _ W pos φ n F edge leaves
  refine ⟨by positivity, by exact_mod_cast mhuge, Sb.rk_bot _, ?_, rank_sub _, ?_, ?_⟩
  · change 0 < rk (⊤ : Sb (copies (Y × R) W))
    rw [Sb.rk_top, copies, Length.apply_bipro]
    exact Finset.sum_pos (fun _ _ => pos) Finset.univ_nonempty
  · intro i lo hi
    exact ⟨loss_aid_iff_state.mp (edge i lo hi).1, loss_aid_iff_state.mp (edge i lo hi).2⟩
  intro l hl j hj
  obtain ⟨Z,leaf⟩ := leaves (2^p+l) (by omega) (by omega)
  exact book_slit A e b tab he hb ⟨l,hl⟩ ⟨j,hj⟩ leaf

end OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid

namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk
open Grid

public theorem pointerGrid [Law.SignAPI.{0}] : PointerGrid := by
  classical
  intro B _
  obtain ⟨m,hm,tab,host⟩ := strong_exists B
  refine ⟨m,hm,?_⟩
  intro p Y _ card Λ _ _ s sep
  let := Fintype.ofFinite Y
  have := (Nat.card_pos_iff.mp (show 0 < Nat.card Y by rw [card]; positivity)).1
  obtain ⟨A⟩ := family_exists sep card
  refine ⟨⋃ l, ⋃ j, alphabet (A l j),
    Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_range _, ?_⟩
  intro D
  filter_upwards [host D] with u hu
  obtain ⟨b,hb⟩ := hu
  intro R _ hR
  let := Fintype.ofFinite R
  have := (Nat.card_pos_iff.mp (show 0 < Nat.card R by rw [hR]; positivity)).1
  obtain ⟨e,he⟩ := layout_exists R hR
  have t : Fintype.card (J m) ≤ 2 ^ Grid.depth m := by simpa [J]
  refine ⟨_, book_alphabet A e b t ?_, book_works A e b t he hb hm⟩
  exact fun l j _ hx => Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨j,hx⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Walk
