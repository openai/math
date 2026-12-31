module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Arena
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Letters

/-!
# Letter packet economics, indices and alphabet sizes

Column cost is the average over rows of squared extraction loss.
Select a packet with length about the cap and low total column
cost. Later pick a row with low loss at all selected letters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Real Stage Lab Finset


/-- Log size of alphabet. -/
def bits (A : Alphabet) := log (Nat.card A)

lemma size_ne (A : Alphabet) : (Nat.card A : ℝ) ≠ 0 :=
  (Nat.cast_pos.mpr Nat.card_pos).ne'

lemma bits_nonneg (A : Alphabet) : 0 ≤ bits A := by
  apply log_nonneg
  exact_mod_cast Nat.card_pos (α := A)

lemma card_circle (n : ℕ) [NeZero n] : Nat.card (circle n) = n :=
  (Nat.card_eq_fintype_card (α := ZMod n)).trans (ZMod.card n)

lemma card_fpi {ι : Type} [Fintype ι] (A : ι → Alphabet) :
    Nat.card (fpi A) = ∏ i, Nat.card (A i) :=
  Nat.card_pi

lemma bits_circle (n : ℕ) [NeZero n] : bits (circle n) = log n := by
  rw [bits, card_circle]

lemma bits_prod (A B : Alphabet) : bits (A.prod B) = bits A + bits B := by
  change log (Nat.card (A × B)) = _
  rw [Nat.card_prod, Nat.cast_mul, log_mul (size_ne _) (size_ne _)]
  rfl

lemma bits_fpi {ι : Type} [Fintype ι] (A : ι → Alphabet) :
    bits (fpi A) = ∑ i, bits (A i) := by
  rw [bits, card_fpi, Nat.cast_prod, log_prod (fun _ _ => size_ne _)]
  rfl

variable {M : Mission} {L : Stage M} {N : ℕ} [NeZero N] {D : L.Sensor N}
  {P : Panel D}

lemma Arena.disk_bits {n : ℕ} [NeZero n] {S : Selection P} (A : Arena S n) :
    bits A.Disk = bits A.O + A.h * (log N + log P.m) := by
  rw [Disk, bits_prod, array, bits_fpi]
  simp only [bits_circle, Nat.cast_mul,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [log_mul (Nat.cast_ne_zero.mpr (NeZero.ne N)) (Nat.cast_ne_zero.mpr (NeZero.ne P.m))]

namespace Selection

variable (S : Selection P)

lemma bits_word :
    bits S.Word = ∑ i, log (S.ℓ i).val := by
  simp [Word, Letter, bits_fpi, bits_circle]

lemma length_le {a : ℝ} (h : ∀ i, a ≤ log (P.ℓ i).val) :
    S.len * a ≤ bits S.Word := by
  rw [bits_word]
  simpa using sum_le_sum (s := univ) (fun i _ => h (S.pick i))

def Writes (w : S.Word) (a : ℕ) : Prop :=
  (a : ℝ) ≤ exp (bits S.Word) ∧ ∀ i, (a : ZMod (S.ℓ i)) = S.coord i w

open Classical in
/-- CRT index, using zero as fallback. -/
def index (w : S.Word) : ℕ :=
  if h : ∃ a, S.Writes w a then h.choose else 0

lemma index_spec (inj : Function.Injective P.ℓ) (w : S.Word) :
    (S.index w : ℝ) ≤ exp (bits S.Word) ∧ ∀ i, (S.index w : ZMod (S.ℓ i)) = S.coord i w := by
  have h : ∃ a, S.Writes w a := by
    obtain ⟨a,r,e⟩ := index_word S.ℓ (inj.comp S.pick.injective) w
    refine ⟨a, ?_, e⟩
    rw [bits, exp_log (Nat.cast_pos.mpr Nat.card_pos)]
    refine Nat.cast_le.mpr (r.le.trans_eq ?_)
    exact (prod_congr rfl (fun i _ => (card_circle (S.ℓ i)).symm)).trans
      (card_fpi S.Letter).symm
  rw [index, dite_eq_left h]; exact h.choose_spec

/-- Scaled losses squared and summed over packet. -/
def loss (b : Band) (g : ℝ) : ℝ :=
  ∑ i, (g * P.loss b (S.pick i))^2

lemma loss_nonneg (b : Band) (g : ℝ) : 0 ≤ S.loss b g :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma loss_one (b : Band) (g : ℝ) (i : Fin S.len) :
    (g * P.loss b (S.pick i))^2 ≤ S.loss b g :=
  single_le_sum (fun j _ => sq_nonneg (g * P.loss b (S.pick j))) (mem_univ i)

end Selection

open scoped BigOperators

namespace Panel

variable (P)

lemma bits_mask : bits P.Mask = ∑ i, log (P.ℓ i).val := by
  simp [Mask, Letter, bits_fpi, bits_circle]

lemma min_bits {a : ℝ} (h : ∀ i, a ≤ log (P.ℓ i).val) :
    P.count * a ≤ bits P.Mask := by
  rw [bits_mask]
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

lemma max_bits {a : ℝ} (h : ∀ i, log (P.ℓ i).val ≤ a) :
    bits P.Mask ≤ P.count * a := by
  rw [bits_mask]
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

/-- Select packet via length minus penalized loss. -/
lemma selection {ι : Type} [Fintype ι] [Nonempty ι]
    (b : ι → Band) (g : ℝ) (cap penalty : ℝ) (hc : 0 < cap) (hp : 0 ≤ penalty)
    (small : ∀ i, log (P.ℓ i).val ≤ cap / 2)
    (enough : cap * (1 + penalty) ≤ bits P.Mask)
    (loss : ∀ j, ∑ i, (g * P.loss (b j) i)^2 ≤ 1) :
    ∃ S : Selection P, bits S.Word ∈ Set.Icc (cap / 2) cap ∧
      penalty * (𝔼 j, S.loss (b j) g) ≤ 1 := by
  let col i := 𝔼 j, (g * P.loss (b j) i)^2
  have col_nn i : 0 ≤ col i := expect_nonneg fun _ _ => sq_nonneg _
  have budget : ∑ i, col i ≤ 1 := by
    unfold col
    rw [← expect_sum_comm]
    exact expect_le univ_nonempty fun j _ => loss j
  let len i := log (P.ℓ i).val
  let score i := len i - cap * penalty * col i
  have rich : cap ≤ ∑ i, score i := by
    rw [P.bits_mask] at enough
    unfold score
    rw [sum_sub_distrib, ← mul_sum]
    rw [le_sub_iff_add_le]
    exact le_trans (by
      rw [mul_add, mul_one]
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) budget)) enough
  obtain ⟨m,f,pos,inj,mem,low⟩ := packet len score cap hc small
    (fun i => sub_le_self _ (mul_nonneg (by positivity) (col_nn i))) rich
  have : NeZero m := ⟨pos.ne'⟩
  let S : Selection P := { len := m, pick := ⟨f,inj⟩ }
  refine ⟨S, by rw [Selection.bits_word]; exact mem, ?_⟩
  unfold score at low
  rw [sum_sub_distrib, ← mul_sum, sub_nonneg] at low
  unfold Selection.loss
  rw [expect_sum_comm]
  apply le_of_mul_le_mul_right _ hc
  rw [mul_comm _ cap, ← mul_assoc, one_mul]
  exact low.trans mem.2

end Panel

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
