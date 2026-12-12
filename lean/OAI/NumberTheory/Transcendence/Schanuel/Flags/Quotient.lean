module

public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Words
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Frame
public import OAI.NumberTheory.Transcendence.Shared.Matrix.BlockDiagonal

/-!
# The vertex quotient

Start with path words (on main slots `ι` together with auxiliary
slots `Fin (m+1) × Bool`, all truncation level `n ≥ 1`). The auxiliary
slots come in pairs. For each pair, retain a length-one letter in
exactly one auxiliary slot (two choices). This gives the Tate-twisted
vertices. Do this in direct sums, and sum out a repetition index
`Cyc`. This file defines the integer matrix (`sender`) for the map
and verifies equivariance.
Also defines the other two arrows in our diagram.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Holonomy Specialization Matrix

abbrev Pair (m : ℕ) := Fin (m+1)
abbrev Aux (m : ℕ) := Pair m × Bool
abbrev Slots (ι : Type) (m : ℕ) := ι ⊕ Aux m
abbrev Big (n : ℕ) (ι : Type) (m : ℕ) := Ix n (Slots ι m)
abbrev Vert (m : ℕ) := Pair m → Bool

abbrev Src (n : ℕ) (ι : Type) (m : ℕ) (Test Cyc : Type) :=
  Big n ι m × (Test × Cyc)
abbrev Mid (n : ℕ) (ι : Type) (m : ℕ) (Test : Type) :=
  Ix n ι × (Test × Vert m)

variable {m n : ℕ} {ι Test Cyc : Type}

-- a.k.a. short
def letter (hn : 1 ≤ n) : W n := ⟨[false], hn⟩

lemma letter_ne (hn : 1 ≤ n) : letter hn ≠ emptyW :=
  fun h => Nat.succ_ne_zero 0 (congrArg len h)

/-- Auxiliary pair row when choosing side `s`. -/
def pairWord (hn : 1 ≤ n) (s b : Bool) : W n :=
  if b = s then letter hn else emptyW

def auxWord (hn : 1 ≤ n) (u : Vert m) : Ix n (Aux m) :=
  fun r => pairWord hn (u r.1) r.2

def decorate (hn : 1 ≤ n) (u : Vert m) (w : Ix n ι) : Big n ι m :=
  Sum.elim w (auxWord hn u)

def primary (w : Big n ι m) : Ix n ι := fun i => w (.inl i)
def aux (w : Big n ι m) : Ix n (Aux m) := fun r => w (.inr r)

lemma decorate_eq (hn : 1 ≤ n) {u v : Vert m} {w w' : Ix n ι} :
    decorate hn u w = decorate hn v w' ↔ w = w' ∧ u = v := by
  constructor
  · intro h
    refine ⟨congrArg primary h, ?_⟩
    funext i
    by_contra ne
    have hi := congrFun h (.inr (i, u i))
    change pairWord hn _ _ = pairWord hn _ _ at hi
    rw [pairWord, pairWord, ite_eq_left rfl, ite_eq_right ne] at hi
    exact letter_ne hn hi
  · rintro ⟨rfl, rfl⟩
    rfl

lemma decorate_iff (hn : 1 ≤ n) (u : Vert m) (w : Ix n ι) (x : Big n ι m) :
    x = decorate hn u w ↔ primary x = w ∧ aux x = auxWord hn u := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    apply funext
    rintro (i|r)
    · rfl
    · exact congrFun h r

variable [Fintype ι]

lemma deg_split (x : Big n ι m) : deg x = deg (primary x) + deg (aux x) := by
  rw [deg, Fintype.sum_sum_type]
  rfl

lemma deg_auxWord (hn : 1 ≤ n) (u : Vert m) :
    deg (auxWord hn u) = m+1 := by
  have h (s b) : len (pairWord hn s b) = if b = s then 1 else 0 := by
    rw [pairWord]; split <;> rfl
  rw [deg, Fintype.sum_prod_type]
  have one (s : Bool) : ∑ b, len (pairWord hn s b) = 1 := by cases s <;> simp [h]
  simp only [auxWord, one]
  simp [Pair]

lemma deg_decorate (hn : 1 ≤ n) (u : Vert m) (w : Ix n ι) :
    deg (decorate hn u w) = (m+1) + deg w := by
  rw [deg_split, add_comm]
  change deg (auxWord hn u) + deg w = _
  rw [deg_auxWord]

/-- In low degree there is a wholly unused auxiliary pair. -/
lemma exists_blank (x : Big n ι m) (hx : deg x ≤ m) :
    ∃ i : Pair m, ∀ b, aux x (i,b) = emptyW := by
  by_contra! h
  have lo : m+1 ≤ deg (aux x) := by
    rw [deg, Fintype.sum_prod_type]
    calc
      m+1 = ∑ _i : Pair m, 1 := by simp [Pair]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨b, hb⟩ := h i
        have pos : 0 < len (aux x (i,b)) :=
          Nat.pos_of_ne_zero (mt (len_eq_zero _).mp hb)
        exact le_trans pos (Finset.single_le_sum
          (f := fun b => len (aux x (i,b)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
  rw [deg_split] at hx
  omega

variable [DecidableEq Test]
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Vertex quotient. -/
def sender (hn : 1 ≤ n) :
    Matrix (Mid n ι m Test) (Src n ι m Test Cyc) R :=
  .of fun i j =>
    if j.2.1 = i.2.1 ∧ j.1 = decorate hn i.2.2 i.1 then 1 else 0

local notation "src" => Src n ι m Test Cyc
local notation "mid" => Mid n ι m Test

lemma map_sender (hn : 1 ≤ n) (φ : R →+* S) :
    (sender hn : Matrix mid src R).map φ = sender hn := by
  ext; simp [sender, apply_ite φ]

lemma sender_apply (hn : 1 ≤ n) (i : mid) (j : src) :
    sender hn i j =
      if j.2.1 = i.2.1 ∧ j.1 = decorate hn i.2.2 i.1 then (1 : R) else 0 := rfl

lemma sender_pure (hn : 1 ≤ n) :
    PreservesDegree (fun j => deg j.1) (fun i => (m+1) + deg i.1)
      (sender hn : Matrix mid src R) := by
  intro i j hij
  rw [sender_apply, ite_eq_right]
  rintro ⟨_, eq⟩
  apply hij
  dsimp only
  rw [eq, deg_decorate, sub_self]

variable [DecidableEq ι]
variable [Fintype Test] [Fintype Cyc]

lemma sender_mul {l : Type*} (hn : 1 ≤ n)
    (M : Matrix src l R) (i : mid) (j : l) :
    ((sender hn : Matrix mid src R) * M) i j =
      ∑ c : Cyc, M (decorate hn i.2.2 i.1, i.2.1, c) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, sender_apply]
  rw [Finset.sum_eq_single (decorate hn i.2.2 i.1)]
  · rw [Finset.sum_eq_single i.2.1]
    · simp
    · intro t _ ht; simp [ht]
    · simp
  · intro w _ hw; simp [hw]
  · simp

lemma sender_epi (hn : 1 ≤ n) [Nonempty Cyc] :
    ∃ M : Matrix src mid R, (sender hn : Matrix mid src R) * M = 1 := by
  classical
  let c : Cyc := Classical.ofNonempty
  refine ⟨.of (fun j i => if j = (decorate hn i.2.2 i.1, i.2.1, c) then 1 else 0), ?_⟩
  ext ⟨w,t,u⟩ ⟨w',t',u'⟩
  rw [sender_mul, Finset.sum_eq_single c]
  · simp only [of_apply, Prod.mk.injEq, decorate_eq, and_true, Matrix.one_apply]
    exact if_congr (and_right_comm.trans and_assoc) rfl rfl
  · intro b _ hb; simp [hb]
  · simp

lemma sender_block [DecidableEq Cyc] (hn : 1 ≤ n)
    (M : Test × Cyc → Matrix (Big n ι m) (Big n ι m) R)
    (i : mid) (j : src) :
    ((sender hn : Matrix mid src R) * blockDiagonal M) i j =
      if j.2.1 = i.2.1 then M j.2 (decorate hn i.2.2 i.1) j.1 else 0 := by
  obtain ⟨_, t, c⟩ := j
  rw [sender_mul, Finset.sum_eq_single c]
  · rw [blockDiagonal_apply]
    dsimp only
    by_cases h : t = i.2.1
    · simp [h]
    · simp [h, Ne.symm h]
  · intro b _ hb
    simp [blockDiagonal_apply, hb]
  · simp

omit [Fintype Cyc] in
lemma block_sender (hn : 1 ≤ n)
    (M : Test × Vert m → Matrix (Ix n ι) (Ix n ι) R)
    (i : mid) (j : src) :
    (blockDiagonal M * (sender hn : Matrix mid src R)) i j =
      if j.2.1 = i.2.1 ∧ aux j.1 = auxWord hn i.2.2
      then M i.2 i.1 (primary j.1) else 0 := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (primary j.1, i.2)]
  · simp [blockDiagonal_apply, sender_apply, decorate_iff]
  · rintro ⟨w,k⟩ _ ne
    by_cases h : i.2 = k
    · subst k
      have ne' : primary j.1 ≠ w := fun e => ne (congrArg (·, i.2) e.symm)
      simp [sender_apply, decorate_iff, ne']
    simp [blockDiagonal_apply, h]
  · simp

open MatrixApprox

omit [DecidableEq ι] in
lemma tensor_split
    (f : Slots ι m → Matrix (W n) (W n) R) (x y : Big n ι m) :
    piKronecker f x y =
      piKronecker (fun i => f (.inl i)) (primary x) (primary y) *
      piKronecker (fun r => f (.inr r)) (aux x) (aux y) := by
  rw [piKronecker_apply, Fintype.prod_sum_type]
  rfl

lemma tensorFamily_split (f : Slots ι m → GL (W n) R)
    (x y : Big n ι m) :
    (tensorFamily f).val x y =
      (tensorFamily (fun i => f (.inl i))).val (primary x) (primary y) *
      (tensorFamily (fun r => f (.inr r))).val (aux x) (aux y) :=
  tensor_split _ _ _

lemma row_of_short {M : Matrix (W n) (W n) R} {a : R}
    (hn : 1 ≤ n) (h : GradedScaling len a M) (s : M (letter hn) emptyW = 0)
    (b t : Bool) (w : W n) :
    M (pairWord hn t b) w =
      if w = pairWord hn t b then a ^ len (pairWord hn t b) else 0 := by
  rcases le_or_gt (len (pairWord hn t b)) (len w) with le | gt
  · rw [h _ _ le]
    exact if_congr eq_comm rfl rfl
  rw [ite_eq_right (fun e => gt.ne (congrArg _ e))]
  rw [pairWord] at gt ⊢
  split_ifs at gt ⊢
  · rw [(len_eq_zero w).mp (Nat.lt_one_iff.mp gt)]
    exact s
  · exact (Nat.not_lt_zero _ gt).elim

lemma tensorFamily_aux_short {f : Aux m → GL (W n) R} {a : R}
    (hn : 1 ≤ n) (h : ∀ r, GradedScaling len a (f r).val)
    (s : ∀ r, (f r).val (letter hn) emptyW = 0)
    (u : Vert m) (w : Ix n (Aux m)) :
    (tensorFamily f).val (auxWord hn u) w =
      if w = auxWord hn u then a ^ (m+1) else 0 := by
  have point (r : Aux m) :
      (f r).val (auxWord hn u r) (w r) =
        if w r = auxWord hn u r then a ^ len (auxWord hn u r) else 0 :=
    row_of_short hn (h r) (s r) _ _ _
  simp only [tensorFamily_val, piKronecker_apply, point, Fintype.prod_ite_zero,
    ← funext_iff, Finset.prod_pow_eq_pow_sum]
  rw [← deg, deg_auxWord]

/-- Compare whole sums with a common tensor action. -/
lemma sender_tensorFamily [DecidableEq Cyc] {f : Slots ι m → GL (W n) R} {a : R}
    (hn : 1 ≤ n) (h : ∀ r, GradedScaling len a (f (.inr r)).val)
    (s : ∀ r, (f (.inr r)).val (letter hn) emptyW = 0) :
    (sender hn : Matrix mid src R) *
        blockDiagonal (fun _ => (tensorFamily f).val) =
      blockDiagonal (fun _ => a ^ (m+1) • (tensorFamily (fun i => f (.inl i))).val) *
        (sender hn : Matrix mid src R) := by
  ext i j
  rw [sender_block, block_sender]
  by_cases he : j.2.1 = i.2.1
  · simp only [he, ite_true, true_and]
    rw [tensorFamily_split]
    rw [show aux (decorate hn i.2.2 i.1) = auxWord hn i.2.2 from rfl,
      show primary (decorate hn i.2.2 i.1) = i.1 from rfl,
      tensorFamily_aux_short hn h s]
    split
    · exact mul_comm _ _
    · exact mul_zero _
  simp [he]

/-! ## The other two arrows -/

variable {I J K V : Type*}

section
open scoped Kronecker

variable (I R)
variable [DecidableEq I]

/-- Integral combinations among copies of an `I`-space. -/
def relay (U : Matrix K J ℤ) : Matrix (I × K) (I × J) R :=
  (1 : Matrix I I R) ⊗ₖ U.map (Int.castRingHom R)

lemma relay_apply (U : Matrix K J ℤ) (i : I × K) (j : I × J) :
    relay R I U i j = if i.1 = j.1 then (U i.2 j.2 : R) else 0 := by
  simp [relay, kroneckerMap_apply, Matrix.one_apply]

lemma relay_pure (U : Matrix K J ℤ) (w : I → ℕ) :
    PreservesDegree (fun j => w j.1) (fun i => w i.1) (relay R I U) := by
  intro i j hij
  rw [relay_apply, ite_eq_right]
  intro eq
  apply hij
  dsimp only
  rw [eq, sub_self]

variable [Fintype I] [Fintype K] [DecidableEq J]

lemma relay_mono (U : Matrix K J ℤ) (mono : ∃ T : Matrix J K ℤ, T * U = 1) :
    ∃ P : Matrix (I × J) (I × K) R, P * relay R I U = 1 := by
  obtain ⟨T, hT⟩ := mono
  refine ⟨relay R I T, ?_⟩
  rw [relay, relay, ← mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.map_mul, hT, Matrix.map_one _ (map_zero _) (map_one _),
    one_kronecker_one]

variable {R I} [Fintype J]

lemma relay_block [DecidableEq K] (U : Matrix K J ℤ) (M : Matrix I I R) :
    relay R I U * blockDiagonal (fun _ => M) =
      blockDiagonal (fun _ => M) * relay R I U := by
  rw [relay, ← kronecker_one, ← kronecker_one,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq J] [Fintype K] in
lemma relay_mulVec (U : Matrix K J ℤ) (v : I × J → R) (k : K) :
    (fun i => (relay R I U *ᵥ v) (i,k)) =
      ∑ j, U k j • (fun i => v (i,j)) := by
  funext i
  rw [Finset.sum_apply, mulVec, dotProduct, Fintype.sum_prod_type_right]
  simp [relay_apply, zsmul_eq_mul]

end

lemma map_relay (I : Type*) [DecidableEq I] (U : Matrix K J ℤ) (φ : R →+* S) :
    (relay R I U).map φ = relay S I U := by
  ext; simp [relay_apply, apply_ite φ]

variable [DecidableEq J]

/-- Read out from one marked copy. -/
def readout (j : J) (M : Matrix V I R) : Matrix V (I × J) R :=
  .of fun i k => if k.2 = j then M i k.1 else 0

lemma map_readout (j : J) (M : Matrix V I R) (φ : R →+* S) :
    (readout j M).map φ = readout j (M.map φ) := by
  ext; simp [readout, apply_ite φ]

lemma readout_pure (j : J) {M : Matrix V I R}
    {d : I → ℕ} {e : V → ℕ} (h : PreservesDegree d e M) :
    PreservesDegree (fun i => d i.1) e (readout j M) := by
  intro i k hik
  simp [readout, h (i := i) (j := k.1) hik]

variable [Fintype I] [Fintype J]

lemma readout_epi [DecidableEq V] (j : J) {M : Matrix V I R}
    (epi : ∃ T : Matrix I V R, M * T = 1) :
    ∃ P : Matrix (I × J) V R, readout j M * P = 1 := by
  obtain ⟨T, hT⟩ := epi
  refine ⟨.of fun k i => T k.1 i, ?_⟩
  rw [← hT]
  ext
  simp [Matrix.mul_apply, Fintype.sum_prod_type, readout]

lemma readout_mulVec (j : J) (M : Matrix V I R) (v : I × J → R) :
    readout j M *ᵥ v = M *ᵥ fun i => v (i,j) := by
  funext k
  simp [mulVec, dotProduct, Fintype.sum_prod_type, readout]

lemma readout_block [Fintype V] (j : J) {M N : Matrix V I R}
    {B : Matrix I I R} {D : Matrix V V R} (h : N * B = D * M) :
    readout j N * blockDiagonal (fun _ => B) = D * readout j M := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, readout_mulVec]
  simp_rw [mulVec_blockDiagonal]
  rw [mulVec_mulVec, h, ← mulVec_mulVec, ← mulVec_mulVec, readout_mulVec]

end OAI.NumberTheory.Transcendence.Schanuel.Flags
