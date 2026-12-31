module

public import OAI.NumberTheory.Langlands.Recording.RecorderAPI
import OAI.NumberTheory.Langlands.Recording.MatchPoint
import OAI.NumberTheory.Langlands.Recording.MatchBoost
import OAI.NumberTheory.Langlands.Recording.MatchUpper
import OAI.NumberTheory.Langlands.Reread
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-!
# The matching motion theorem

For the support bound we sum single-position estimates in
quadrature. Indeed the shear addends commute and one can invert any
one of the shears by conjugation (via a sign flip, zero cost).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Recording
namespace matchMotion

open CategoryTheory.Langlands

open scoped Ac
open Equiv

attribute [local instance_reducible] Room.twice Room.slot

variable {C : Ac.{0}} [Tensor C] {I S : Type}
    (A : Room I C)

def minus (W : C) : IsoA (bip W W) (bip W W) where
  hom := bip.map (-aid W) (aid W)
  inv := bip.map (-aid W) (aid W)
  hom_inv := bip.ext_out (by simp) (by simp)
  inv_hom := bip.ext_out (by simp) (by simp)

lemma shear_minus (f g : A.End) (i j) (h : g i j = -f i j) :
    A.shear f i j ≫ₐ (minus (A.left i)).hom ▷ₐ _ =
      (minus (A.left i)).hom ▷ₐ _ ≫ₐ A.shear g i j := by
  simp only [Room.shear, Room.twice, Room.pair, minus, Mor.add_seq, Mor.seq_add,
    Mor.aid_seq, Mor.seq_aid, Mor.seq_assoc, h]
  rw [raₐ% tMap_seq_tMap, tMap_seq_tMap]
  simp [neg_tMap]

variable [Finite S] [Fintype I]
    [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]
    {X : S → C} (p : S → Perm I) (F : Score (Sb (bipro X)))

lemma shear_cost_signs (f g : A.End)
    (h : ∀ i, (∀ j, f i j = g i j) ∨ (∀ j, g i j = -f i j)) :
    (matchMotion p F).shear A f = (matchMotion p F).shear A g := by
  have h' (i : I) : ∃ e : IsoA (A.twice.left i) (A.twice.left i), ∀ j,
      A.shear f i j ≫ₐ e.hom ▷ₐ _ = e.hom ▷ₐ _ ≫ₐ A.shear g i j := by
    rcases h i with hi | hi
    · refine ⟨.refl _, fun j => ?_⟩
      rw [IsoA.refl_hom, tMap_aid, Mor.seq_aid, Mor.aid_seq, Room.shear, hi]
      rfl
    · exact ⟨minus _, fun j => shear_minus _ _ _ i j (hi j)⟩
  choose e he using h'
  let z : IsoA A.twice.slot A.twice.slot :=
    (tAllIso e).tensor (tAllIso (fun _ => .refl _))
  rw [Motion.shear, Motion.shear, cost_eq _ _ (shear_auto A f),
      cost_eq _ _ (shear_auto A g), IsoA.cost_square _ _ _ (iso X p (shear_auto A g))
        ((IsoA.refl _).tensor z) ((IsoA.refl _).tensor z), IsoA.refl_tensor_score]
  rw [iso_hom, iso_hom, show ((IsoA.refl _).tensor z).hom =
      matched X p (A.twice.ofLeft (fun i => (e i).hom)) from
        (matched_local (A:=A.twice) (B:=A.twice) X p (fun i => (e i).hom) (fun _ => aid _)).symm,
    ← matched_seq, ← matched_seq]
  exact congrArg _ (funext fun i => funext (he i))

lemma shear_cost_sq (hf : F.L2) (f g : A.End)
    (h : ∀ i, (∀ j, f i j = 0) ∨ (∀ j, g i j = 0)) :
    (matchMotion p F).shear A (f + g) ^ 2 ≤
      (matchMotion p F).shear A f ^ 2 + (matchMotion p F).shear A g ^ 2 := by
  let e := fun a => iso X p (shear_auto A a)
  have add (a b) : (e a).trans (e b) = e (a+b) := IsoA.ext (shear_seq X p A a b)
  let G := F.cylinder A.twice.slot
  have cost (a) : (matchMotion p F).shear A a = G.nd2 ((e a).score G) :=
    cost_eq p F (shear_auto A a)
  rw [cost, cost, cost, ← add]
  apply IsoA.nd2_trans_sq (hf.cylinder _)
  · rw [add, add, add_comm]
  · rw [add, show (e g).symm = e (-g) from IsoA.ext (shear_inv ..),
      add, ← cost, ← cost]
    apply le_of_eq
    apply shear_cost_signs
    intro i
    rcases h i with hi | hi
    · right; simp [hi]
    · left; simp [hi]

lemma support_sq {K ε : ℝ} (hk : 0 ≤ K) (hf : F.L2)
    (hl : EventLoss F p K) (he : 0 ≤ ε)
    (f : A.End) (h : A.Small f ε) :
    (matchMotion p F).shear A f ^ 2 ≤ Fintype.card I * (2 * K ^ 2 * ε) := by
  classical
  let g := fun s : Finset I => (fun i j => if i ∈ s then f i j else 0 : A.End)
  suffices ∀ s, (matchMotion p F).shear A (g s) ^ 2 ≤ s.card * (2 * K ^ 2 * ε) from
    (show g Finset.univ = f by simp [g]) ▸ this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    have e : iso X p (shear_auto A (g ∅)) = .refl _ := by
      apply IsoA.ext
      rw [iso_hom, IsoA.refl_hom, ← matched_aid X p]
      congr 1
      exact funext fun i => funext fun j => shear_zero_at A _ i j (by simp [g])
    rw [Motion.shear, cost_eq _ _ (shear_auto A _), e, IsoA.cost, IsoA.refl_score]
    simp
  | @insert i s hi ih =>
    have e : g (insert i s) = g s + g {i} := by
      funext k j
      by_cases hk : k = i <;> simp [g, hk, hi]
    rw [e, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    apply (shear_cost_sq A p F hf _ _ _).trans
    · exact add_le_add ih (point_cost p i F A hk hl he _
        (fun k hk j => by simp [g,hk]) (fun j => by simpa [g] using h i j))
    · intro k
      by_cases hk : k = i <;> simp [g,hk,hi]

lemma good {K d B δ : ℝ} (hf : F.L2) (hl : EventLoss F p K)
    (hk : 0 ≤ K) (hd : 0 < d) (hB : 2 * K * √(Fintype.card I) ≤ B * d)
    (hb : 2 * bitCost F p ≤ δ * d) :
    ((matchMotion p F).divide d).Good B δ where
  nonneg _ _ _ ha := div_nonneg (cost_nonneg p F ha) hd.le
  triangle _ _ _ _ ha hb := by
    simp only [Motion.divide, ← add_div]
    exact div_le_div_of_nonneg_right (cost_seq p F hf ha hb) hd.le
  cost_left A a _ ha := by simp [Motion.divide, cost_left p F A a ha]
  boost _ b _ _ hb ha := congrArg (· / d) (cost_boost p F b ha hb)
  upper _ _ _ _ _ _ _ _ _ ha hb hu :=
    div_le_div_of_nonneg_right (upper p _ F hf ha hb hu) hd.le
  bit A f ha := (div_le_iff₀ hd).mpr ((shear_right A f p F hf ha).trans hb)
  support A f ε he _ h := by
    refine (div_le_iff₀ hd).mpr ?_
    rw [mul_right_comm B]
    apply le_trans _ (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _))
    apply le_of_sq_le_sq _ (by positivity)
    apply (support_sq A p F hk hf hl he f h).trans
    rw [mul_pow, Real.sq_sqrt he, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hp : 0 ≤ Fintype.card I * K ^ 2 * ε := by positivity
    linarith

end matchMotion

public theorem hasMatchMotion : HasMatchMotion where
  good hf _ := matchMotion.good _ _ hf

end OAI.NumberTheory.Langlands.Recording
