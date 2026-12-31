module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Band
import OAI.NumberTheory.Langlands.AF.AFProdSb

/-!
# Coupling a band of two flags by strict columns

An induction, keeping track of the ability to tensor by
any complement and realize the band payout on the nose.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan

open CategoryTheory.Langlands
open scoped Ac

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]

variable {N : Ac.{0}} [Tensor N]
variable {J : TFun N (FB C)}

open Filter

omit [GenericKit] in
private lemma split {D H : Ac} [Abel H]
    (F : AF D H) {A B X : D} (f : Mor A X) (g : Mor B X)
    (S : Sb (F A)) (T : Sb (F B)) :
    (F.map (bip.desc f g)).push (F.prodSb S T) =
      (F.map f).push S ⊔ (F.map g).push T := by
  rw [AF.prodSb_eq_sup, Mor.push_sup,
    ← Mor.seq_push, ← F.map_seq, bip.inl_desc,
    ← Mor.seq_push _ _ T, ← F.map_seq, bip.inr_desc]

variable {X Y Z V : FB C}

section
omit [LocalCore C] [SemTensor C] [TailTensor C]

lemma ship_bot (f : Mor X Y) : ship f ⊥ = ⊥ := Mor.push_bot _

lemma ship_desc (f : Mor V X) (g : Mor Z X) :
    ship (bip.desc f g) ⊤ = ship f ⊤ ⊔ ship g ⊤ := by
  rw [← (gen C).prodSb_top V Z]
  exact split ..

lemma ship_zero (Y : FB C) (S : Cut X) : ship (0 : Mor X Y) S = ⊥ := by
  rw [ship, AF.map_zero, Mor.zero_push]

/-- One leg: strict and fitting in the current slice. -/
def InSlice (S : Cut X) (i : Mor Z X) :=
  i.StrictMono ∧ ship i ⊤ ≤ S

lemma slice_zero (S : Cut X) : InSlice S (0 : Mor 0 X) := by
  constructor
  · apply Mor.StrictMono.of_seq (g := (0 : Mor X 0))
    rw [Mor.seq_zero, ← Mor.aid_zero]
    exact strict_aid _
  · rw [ship_zero]; exact bot_le

lemma Inserts.desc {S T : Cut X} {c : Mor V X} (hc : Inserts S T c)
    {i : Mor Z X} (hi : InSlice S i) (le : S ≤ T) :
    InSlice T (bip.desc c i) := by
  refine ⟨hc.2 hi.1 hi.2, ?_⟩
  rw [ship_desc]
  exact sup_le hc.1 (hi.2.trans le)

end

/-- A pair of strict columns coupling two flags, able to
carry the given payout universally. -/
def Carries (P : ℝ → Cut X) (Q : ℝ → Cut Y) (g : ℝ → ℝ) (x bill : ℝ) :=
  ∃ Z, ∃ i : Mor Z X, ∃ j : Mor Z Y,
    InSlice (P x) i ∧ InSlice (Q x) j ∧
    ∀ (B : FB C) (t : ℝ) (R : ℝ → Cut B), (∀ y, rk (R y) = t * g y) →
      ∀ S T, (∀ y, rect (P y) (R y) ≤ S) → (∀ y, rect (Q y) (R y) ≤ T) →
        ∃ U, ship (i ▷ₐ B) U ≤ S ∧ ship (j ▷ₐ B) U ≤ T ∧ rk U = t * bill

variable {P : ℝ → Cut X} {Q : ℝ → Cut Y} {g : ℝ → ℝ} {x y b : ℝ}

lemma carries_zero : Carries P Q g x 0 := by
  refine ⟨0, _, _, slice_zero _, slice_zero _, ?_⟩
  intro B t R _ S T _ _
  exact ⟨⊥, (ship_bot _).trans_le bot_le, (ship_bot _).trans_le bot_le,
    by rw [Sb.rk_bot, mul_zero]⟩

private lemma shipStep {B : FB C} {U : Cut (Z ⊗ₒ B)} {L : Cut B}
    {i : Mor Z X} {c : Mor V X} {p : Cut X} {S : Cut (X ⊗ₒ B)}
    (hc : ship c ⊤ ≤ p) (hs : rect p L ≤ S) (hi : ship (i ▷ₐ B) U ≤ S) :
    ship (bip.desc c i ▷ₐ B)
      (((tRight B).seq (gen C)).prodSb (rect (X := V) ⊤ L) U) ≤ S := by
  have l : ship (c ▷ₐ B) (rect ⊤ L) ≤ S := by
    rw [ship_rect, ship_id]
    exact (rect_mono hc le_rfl).trans hs
  exact (split ((tRight B).seq (gen C)) c i (rect ⊤ L) U).trans_le
    (sup_le l hi)

variable [Subsingleton (Eval C)]

lemma Carries.step (h : Carries P Q g y b)
    (lp : P y ≤ P x) (lq : Q y ≤ Q x)
    {c : Mor V X} {d : Mor V Y}
    (hc : Inserts (P y) (P x) c) (hd : Inserts (Q y) (Q x) d) :
    Carries P Q g x (area V * g x + b) := by
  obtain ⟨Z, i, j, hi, hj, pay⟩ := h
  refine ⟨bip V Z, _, _, hc.desc hi lp, hd.desc hj lq, ?_⟩
  intro B t R hr S T hs ht
  obtain ⟨U, us, ut, ru⟩ := pay B t R hr S T hs ht
  refine ⟨_, shipStep hc.1 (hs x) us, shipStep hd.1 (ht x) ut, ?_⟩
  calc
    _ = rk (rect (X := V) ⊤ (R x)) + rk U := ((tRight B).seq (gen C)).len_prodSb ..
    _ = _ := by rw [ru, rank_rect, rank_top, hr, mul_add, mul_left_comm]

lemma Band.assemble (band : Band (fun z => rk (P z)) (fun z => rk (Q z)) g x b)
    (mp : Antitone P) (mq : Antitone Q)
    (E : Equipment J) (vx : Wired J X) (vy : Wired J Y) :
    ∀ᶠ W in E.fresh,
      Carries (fun z => rect (Y := W) (P z) ⊤) (fun z => rect (Y := W) (Q z) ⊤)
        g x b := by
  induction band with
  | nil => exact .of_forall (fun _ => carries_zero)
  | @cons x y m bill le pos p q _ ih =>
    obtain ⟨V, vv, rfl⟩ := E.supply m pos
    filter_upwards [ih, E.good, E.column vx vv (le_sub_iff_add_le.mp p),
      E.column vy vv (le_sub_iff_add_le.mp q)] with W h good p' q'
    obtain ⟨c, hc⟩ := p'
    obtain ⟨d, hd⟩ := q'
    have w := h.step (rect_mono (mp le) le_rfl) (rect_mono (mq le) le_rfl) hc hd
    rwa [area_tensor, good.2, mul_one] at w

end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
