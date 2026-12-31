module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.Ledger

/-!
# Kindle a candidate candle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.Ledger

open CategoryTheory.Langlands Combinatorics.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

variable [Serre.Available.{u}]
  {X : Role U r} {b : Audio f C P v} {D : Program} {n : ℕ}

variable {L : Reed X b a N D n} {δ : ℝ} (M : L.Ledger δ)

/-- Flame at a stored key. At root include the core gem. -/
def flame (t : ℝ) (g : D.Key) : X.Tag b N :=
  fun i m => head t (M.list i m) g ⊔ (if g.1 = 0 then L.foot t i m else ⊥)

lemma anti (t i m) : Antitone fun g => M.flame t g i m := by
  intro g j le
  unfold flame
  apply sup_le_sup
  · exact Finset.sup_mono (fun _ hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, le.trans (Finset.mem_filter.mp hp).2⟩)
  · by_cases hj : j.1 = 0
    · have : g.1 = 0 := le_antisymm
        ((show g.1 ≤ j.1 from le).trans_eq hj) (D.keys.nonneg g.2)
      rw [ite_eq_left hj, ite_eq_left this]
    · rw [ite_eq_right hj]
      exact bot_le

lemma root (t i m) : L.foot t i m ≤ M.flame t D.keys.root i m := by
  rw [flame, ite_eq_left (show D.keys.root.1 = 0 from rfl)]
  exact le_sup_right

lemma stays (t g) : Stays D.P n (M.flame t g) := by
  have h := ((L.gem t).rate (N := N) L.play D.P D.Ppos.le n).stays
  unfold Stays at *
  filter_upwards [L.item_stop, h] with i stop h m hm
  unfold flame
  refine killed_cut_sup (Fine.stopped _ _ (fun p _ => stop m p t)) ?_
  split
  · exact h m hm
  · exact killed_cut_iff.mpr bot_le

lemma tailCard (g : D.Key) :
    ∃ κ > 0, On N U n fun i m =>
      (tail (M.list i m) g).card * X.cent b i ≤ κ * X.buck b i := by
  obtain ⟨κ, hk⟩ := M.card
  refine ⟨max 1 κ, by positivity, ?_⟩
  filter_upwards [hk] with i hi m hm
  refine le_trans ?_ ((hi m hm).trans (mul_le_mul_of_nonneg_right
    (le_max_right ..) (buck_pos ..).le))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Finset.card_le_card (Finset.filter_subset ..))) (cent_pos ..).le

lemma near (t g) : Nearer n (M.flame t g) (L.foot t) := by
  obtain ⟨κ, kp, hk⟩ := M.tailCard g
  intro ε he
  filter_upwards [hk, L.near t _ (div_pos he kp)] with i hk h m hm
  have le : (if g.1 = 0 then L.foot t i m else ⊥) ≤ L.foot t i m := by split; rfl; exact bot_le
  refine (gap_sup₂_left ..).trans ?_
  rw [gap_eq_zero.mpr le, add_zero]
  refine (gap_sup_left ..).trans ((Finset.sum_le_sum (fun p _ => h m hm p)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hk m hm)
    (mul_nonneg (div_pos he kp).le (v.width_pos i).le)).trans ?_)
  · exact le_of_eq (by ring)
  · exact le_of_eq (by field_simp)

lemma earns (t) (g : D.Key) :
    Earns L.play (hot a t g.val) D.P n (strip r v a D.pay) (M.flame t g) := by
  by_cases gz : g.val = 0
  · rw [gz, hot, Pi.single_zero, add_zero]
    exact Earns.via (M.stays ..) ((L.gem t).rate L.play _ D.Ppos.le _).stays
      (M.near _ _) ((L.gem t).earns _ D.Ppos.le _ _)
  intro ε he
  obtain ⟨κ, kp, hk⟩ := M.tailCard g
  have dp := div_pos (half_pos he) kp
  refine ⟨_, dp, ?_⟩
  obtain ⟨_, _, cheap⟩ := X.bead_rate (N := N) b L.play (hot a t g) D.Ppos.le
  have st := M.stays t g
  unfold Stays at st
  filter_upwards [hk, L.item_stop, cheap, st] with i hk stop cheap st m hm
  refine Grant.array dp.le (div_mul_cancel₀ _ kp.ne').le (v.width_pos i).le
    (buck_pos ..).le (st m hm) (Mark.item t) _ (fun p _ => stop m p t) (hk m hm) ?_ ?_
  · rw [flame, ite_eq_right gz, sup_bot_eq, head, gap_self]
    exact mul_nonneg (half_pos he).le (mul_nonneg (v.width_pos i).le (buck_pos ..).le)
  · intro f hf p hp
    refine (f.mono (cheap m _ _).killed (p.sale t (g := g.1) (Finset.mem_filter.mp hp).2)).trans ?_
    exact hf _ (Set.mem_iUnion₂.mpr ⟨p.x, p.pays, p.c, p.site, rfl⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.Ledger
