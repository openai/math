module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge.TokenPocket
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge.Reach
import OAI.ArithmeticGeometry.Langlands.Packing
import OAI.NumberTheory.Langlands.Equip.EquipPlus

/-!
# The hidden reading versus a Frobenius reading

On any linked edge, the bounded house of the common trace and the
height schedule let us erase the low pocket token from the high
reading at cost uniformly few carries. See lem:budget-hidden.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open NumberField Filter

/-! ## Expanding the raw reading

We always charge to a single sum of lifted numbers. -/

variable (c : Challenge) (t : ℕ) (g : AbsGal c.P.F)
    (l : c.C.Tags) (tag : c.C.Tags → c.First t)

/-- Y-action. -/
private def tally (s : Bool) : c.Page t →+ c.Chip t s where
  toFun x := ∑ i, Word.mk _ ((c.P.sheet s).Y g i) * x (.src (s,i))
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]

/-- Sum of lifted cells on one side. -/
private def bill (x : c.Page t) (s : Bool) : 𝓞 c.P.E :=
  ∑ i, (c.P.sheet s).codec.τ
    (Word.reduce (c.tierOf_le t l s)
      (Word.mk _ ((c.P.sheet s).Y g i) * x (.src (s,i))))

private lemma bill_red (x : c.Page t) (s : Bool) :
    (c.P.sheet s).codec.red _ (bill c t g l x s) =
      Word.reduce (c.tierOf_le t l s) (tally c t g s x) := by
  simp [bill, tally, map_sum]

private lemma bill_rank (x : c.Page t) (h : c.rank = true) :
    bill c t g l x false = 0 := by
  have hz : c.tierOf t l false = 0 := by simp [tierOf, cut, b, B, h]
  have z : ∀ x : Word c.P.first.K (c.tierOf t l false), x = 0 := by
    rw [hz]
    have e : (1 : Word c.P.first.K 0) = 0 := by
      simpa using Word.pow_eq_zero (K := c.P.first.K) (n := 0)
    exact fun x => by rw [← one_mul x, e, zero_mul]
  exact Finset.sum_eq_zero fun _ _ => (congrArg c.P.first.codec.τ (z _)).trans (Codec.τ_zero _)

private lemma raw_expand (x : c.Page t) :
    c.raw t g l tag x = tally c t g false x -
      c.P.first.codec.red _ (bill c t g l x c.rank) +
        ∑ k, tag k * x (.tag k) := by
  have e₁ : (∑ k, c.rawFirst t g l k (x (.src (false,k)))) =
      tally c t g false x - c.P.first.codec.red _ (bill c t g l x false) := by
    rw [bill, map_sum]
    simp only [rawFirst, Codec.high, Finset.sum_sub_distrib]
    rfl
  rw [raw, rawBase, e₁]
  congr 1
  cases h : c.rank
  · simp [rawSecond, h]
  · rw [bill_rank _ _ _ _ _ h, map_zero, sub_zero, sub_eq_add_neg]
    congr 1
    simp only [rawSecond, h, Bool.cond_true, Finset.sum_neg_distrib, bill, map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold Codec.move
    exact congrArg (fun w => c.P.first.codec.red _ (c.P.second.codec.τ w))
      (Word.reduce_refl _).symm

private lemma house_bill (x : c.Page t) :
    house (bill c t g l x c.rank : c.P.E) ≤
      Fintype.card c.C.Ax * c.redSide.codec.C * c.redSide.codec.base ^ c.tier t l := by
  change house (algebraMap _ c.P.E (bill c t g l x c.rank)) ≤ _
  rw [bill, map_sum]
  rw [mul_assoc, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact (house_sum_le_sum_house ..).trans (Finset.sum_le_sum fun _ _ =>
    c.redSide.codec.house_τ _)

/-! ## Carrying -/

variable {c} {k : c.C.Ax} (a : c.Coin k)

private def Agrees (s : Bool) (z : 𝓞 c.P.E) : Prop :=
  Word.mk (c.height t s) ((c.P.sheet s).low a.u ⬝ᵥ (c.P.sheet s).Y g) =
    (c.P.sheet s).codec.red (c.height t s) z

private lemma tally_put (s : Bool) (hs : s = false ∨ c.rank = true)
    {z} (hz : Agrees t g a s z) (y : c.Token t) :
    tally c t g s (a.put t y) =
      (c.P.sheet s).codec.red _ (c.redSide.codec.τ y * z) := by
  rw [map_mul, ← hz, dotProduct, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Coin.put, ite_eq_left hs, map_mul]
  rw [mul_comm, mul_assoc]

private def carry (x : c.Page t) (y : c.Token t) (z : 𝓞 c.P.E) : 𝓞 c.P.E :=
  c.redSide.codec.τ y * z -
    (bill c t g l (x + a.put t y) c.rank - bill c t g l x c.rank)

private lemma carry_raw {z} (hz : Agrees t g a false z)
    (x : c.Page t) (y : c.Token t) :
    c.raw t g l tag (x + a.put t y) - c.raw t g l tag x =
      c.P.first.codec.red _ (carry t g l a x y z) := by
  have e : ∑ k, tag k * (x + a.put t y) (.tag k) = ∑ k, tag k * x (.tag k) := by
    simp [Coin.put]
  rw [raw_expand, raw_expand, map_add, tally_put _ _ _ _ (Or.inl rfl) hz,
    carry, map_sub, map_sub, e, add_sub_add_right_eq_sub]
  change _ + c.P.first.codec.red _ _ - _ - _ = _
  abel

private lemma carry_red {z} (hz : Agrees t g a c.rank z)
    (x : c.Page t) (y : c.Token t) :
    (c.P.sheet c.rank).codec.red (c.tier t l) (carry t g l a x y z) = 0 := by
  rw [carry, map_sub, map_sub, bill_red, bill_red, map_add,
    tally_put _ _ _ _ (by cases c.rank <;> simp) hz, map_add, Codec.reduce_red]
  abel

private def charge (c : Challenge) :=
  ((1 : ℝ) + 2 * Fintype.card c.C.Ax) * c.redSide.codec.C

private lemma charge_pos (c : Challenge) : 0 < c.charge :=
  mul_pos (by positivity) c.redSide.codec.C_pos

private lemma house_carry {z : 𝓞 c.P.E}
    (hz : c.redSide.codec.base ^ c.tev t * house (z : c.P.E) ≤
          c.redSide.codec.base ^ c.tier t l)
    (x : c.Page t) (y : c.Token t) :
    house (carry t g l a x y z : c.P.E) ≤
      c.charge * c.redSide.codec.base ^ c.tier t l := by
  unfold carry
  have h : house ((c.redSide.codec.τ y : c.P.E) * z) ≤
      c.redSide.codec.C * c.redSide.codec.base ^ c.tier t l := by
    refine (house_mul_le ..).trans
      ((mul_le_mul_of_nonneg_right (c.redSide.codec.house_τ y) (house_nonneg _)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hz c.redSide.codec.C_pos.le
  refine (House.house_sub_le ..).trans ?_
  refine le_trans (add_le_add h <|
    (House.house_sub_le ..).trans (add_le_add (house_bill ..) (house_bill ..))) ?_
  unfold charge
  exact le_of_eq (by ring)

private lemma erase_equip (h : ∃ k, tag k = 1) :
    Equip (c.raw t g l tag ∘ (a.pocket t).erase) := by
  rcases h with ⟨j,hj⟩
  refine Equip.of_translation (fun d => ⟨Pi.single (.tag j) d, fun x => ?_⟩)
  rw [Function.comp_apply, Pocket.erase_add, raw_add_single, hj, one_mul]
  · rfl
  · apply a.ker_of_bank
    intro i hi
    rcases c.bank_subset hi with ⟨_,rfl⟩
    exact Pi.single_eq_of_ne (by simp) _

variable (c)

/-- Uniform log traffic bound for linked labels. -/
@[expose] def SoundFee (D : ℝ) : Prop :=
  ∀ (k : c.C.Ax) (a : c.Coin k) g l,
    c.Reach t (c.shift t l) a.u g →
      ∀ tag, logSize (Set.range (c.raw t g l tag - c.raw t g l tag ∘ (a.pocket t).erase)) ≤ D

theorem exists_soundFee :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in atTop, c.SoundFee t D := by
  refine ⟨(2 * c.charge + 1)^c.P.δ,
    pow_nonneg (add_nonneg (by have := c.charge_pos; positivity) zero_le_one) _, ?_⟩
  filter_upwards [c.token_price] with t ht
  rintro k a g l ⟨z, hz, he⟩ tag
  have hh : c.redSide.codec.base ^ c.tev t * house (z : c.P.E) ≤
      c.redSide.codec.base ^ c.tier t l := by
    rw [← canonicalEmbedding.norm_le_iff] at hz
    exact (mul_le_mul_of_nonneg_left hz (pow_nonneg c.redSide.codec.base_pos.le _)).trans (ht l)
  let p := a.pocket t
  let f := fun x => carry t g l a (p.erase x) (p.read x) z
  have hp := c.redSide.codec.packing (n := c.tier t l) c.charge_pos.le 0 (S := Set.range f)
    (by
      rintro _ ⟨x,rfl⟩
      exact ⟨carry_red _ _ _ _ (he _) _ _, house_carry _ _ _ _ hh _ _⟩)
  have hlog : logSize (Set.range f) ≤ (Set.range f).ncard :=
    Real.log_le_self (by positivity)
  refine le_trans ?_ (hlog.trans hp.2)
  refine le_trans ?_ (logSize_image_le (c.P.first.codec.red (c.n t)) _ hp.1)
  refine logSize_mono ?_ (hp.1.image _)
  rintro _ ⟨x,rfl⟩
  refine ⟨f x, ⟨x,rfl⟩, ?_⟩
  have e : p.erase x + a.put t (p.read x) = x := sub_add_cancel _ _
  have hd := carry_raw t g l tag a (he false) (p.erase x) (p.read x)
  rw [e] at hd
  exact hd.symm

variable {c t}

theorem SoundFee.pairing {D : ℝ} (h : c.SoundFee t D)
    {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] {B : Book (c.Page t) X} (hB : B.Sparse)
    (hr : c.Reach t (c.shift t l) a.u g) (ht : ∃ k, tag k = 1) :
    pairing (B (a.debt t)) (B (c.rawRead t g l tag ht).point) ^ 2 ≤
      B.rate ^ 2 * (200 * (1 + 2 * D) * Real.log (Nat.card (c.Token t))) :=
  (a.pocket t).pairing_erase_bound hB _ (erase_equip _ _ _ _ _ ht) (h _ a _ _ hr _)

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge
