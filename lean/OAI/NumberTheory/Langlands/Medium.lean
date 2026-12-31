module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Debit
import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
# Consequences of the pre-price slot laws
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.Langlands.AR.Stationary

variable {I : Type} {n : I → ℝ} {R : AR n} (S : R.Stationary)
include S

lemma sp_inf_len_mono (v : I) {X : R.C} (U V : Sb (R.gen X)) {a b c d : ℝ}
    (h : b-a ≤ d-c) :
    rk (R.sp v U a b ⊓ R.sp v V a b) ≤ rk (R.sp v U c d ⊓ R.sp v V c d) := by
  calc
    _ ≤ rk (R.sp v U (a + (c-a)) (b + (c-a)) ⊓ R.sp v V (a + (c-a)) (b + (c-a))) := by
      rw [← S.move_sp, ← S.move_sp]
      exact ((S.clock v X).len_move (c-a) _).symm.trans_le
        (rk_mono (le_inf ((S.clock v X).mono _ inf_le_left) ((S.clock v X).mono _ inf_le_right)))
    _ ≤ _ := by
      rw [add_sub_cancel]
      have hb : b + (c - a) ≤ d := by linarith
      refine ((len _).sb_push_monic ((R.win_law v X).monic c hb) _).symm.trans_le ?_
      rw [← Sb.rk_eq]
      refine rk_mono ?_
      exact le_inf
        ((Mor.push_mono _ inf_le_left).trans ((R.sp_strict v U).isSub le_rfl hb))
        ((Mor.push_mono _ inf_le_right).trans ((R.sp_strict v V).isSub le_rfl hb))

end OAI.NumberTheory.Langlands.AR.Stationary

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

open OrdFrame Mixed

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {F : GField} {m : o.Axes} {U V : o.Width} {i : Ix}
  {f g : Profile F.G} {n : ℕ}

namespace Slots
variable (h : M.Slots)
include h

lemma slot_mono (hf : f.Step) (hg : g.Step) (hle : f ≤ g) :
    M.slot F m U f ≤ M.slot F m U g := by
  rw [← sup_eq_right, ← h.slot_sup hf hg, sup_eq_right.mpr hle]

lemma slot_top (hf : f.Step) (hb : U.w ≤ f.mass) :
    M.slot F m U f = ⊤ :=
  eq_of_le_of_rk_ge le_top (by rw [M.mass, h.slot_rank hf, min_eq_left hb])

lemma valid (hp : 0 < m.ρ) (hu : 0 < U.w) : (M.reed F m U).Valid (m.r F) U.w where
  w_pos := hu
  rk_pos := (M.mass F m U).symm ▸ mul_pos (m.r_pos hp F) hu
  sup := h.slot_sup
  rank {f} hf := by
    change rk (M.slot ..) = _
    rw [h.slot_rank hf, M.mass, ← mul_assoc, mul_div_cancel_right₀ _ hu.ne']
    exact mul_comm ..
  rank_top := M.mass ..
  index_rank := M.index_rank
  index_sup := M.index_sup

lemma steps (hop : Hop U.w V.w i) :
    (M.reed F m U).Steps (M.reed F m V) i (M.gen.map (rad F m U V i)).push :=
  ⟨h.rad_slot hop,M.push_index hop⟩

lemma journal (hop : Hop U.w V.w i) (hf : f.Step) (hb : f.mass ≤ V.w) :
    M.Journal (M.slot F m U f) i (M.slot F m V f) where
  hop := hop
  push := h.rad_slot hop hf
  rk_eq := by
    rw [h.slot_rank hf, h.slot_rank hf, min_eq_right hb, min_eq_right]
    refine hb.trans ?_
    rw [← hop.sub_degree]
    exact sub_le_self _ (Ix.degree_nonneg hop.nn)

end Slots

/-- Loss bound for crossing at a different prime, along a projection at q.
The cost saving at q (all sectors) is essential for uniformity. -/
lemma Medium.loss_le (h : M.Medium) (hF : F ≤ T.K n)
    (m : o.Axes) (q : Nat.Primes) {t w : ℝ} (hop : Hop U.w w (Finsupp.single q t))
    (b : Bin F) (hb : b.profile.mass ≤ w) (hu : b.active q ≤ U.w)
    (v : FinPlace (T.K n)) (haway : v.p ≠ q) (H : ℝ) :
    v.toPlace.weight * M.loss m U n v b.profile (Finsupp.single q t) H ≤
      m.ρ * b.ω * b.fee (M.C F) w := by
  let V := o.width w
  have hV : w = V.w := (width_w hop.tgt).symm
  have j : M.Journal (M.slot F m U b.profile) (Finsupp.single q t) (M.slot F m V b.profile) :=
    h.toSlots.journal (by rwa [← hV]) b.step (hb.trans_eq hV)
  have hw : w ≤ U.w := by rw [← hop.sub_degree]; exact sub_le_self _ (Ix.degree_nonneg hop.nn)
  rw [← add_le_add_iff_right (m.ρ * b.ω * t), ← mul_add,
    show b.fee (M.C F) w + t = b.fee (M.C F) U.w by
      rw [Bin.fee, Bin.fee, ← hop.sub_degree, Finsupp.degree_single]; ring]
  refine EReal.coe_le_coe_iff.mp (le_trans (le_trans (le_add_of_nonneg_left (M.h_nonneg _))
    (j.claim_away q (s := m.ρ * b.ω * t) ?_ v haway H))
      (h.slot_cost b (hb.trans hw)))
  intro u
  obtain ⟨I,hI⟩ := (h.loss_ge (m := m) hF u b.step ⟨b.cover q,
    le_trans (b.cover_charge q).le hu⟩ hop.nn hop.degree_le).exists
  refine ⟨I, le_trans ?_ hI⟩
  rw [Finsupp.single_eq_same, ← b.moment, ← mul_assoc]
  exact le_rfl

namespace Full
open Filter

variable (h : M.Full) (hF : F ≤ T.K n)
include h hF

lemma away {p : Nat.Primes} (v : AbovePrime (T.K n) p)
    (hf : f.Step) (hi : 0 ≤ i) (hfit : f.mass + i.degree ≤ U.w)
    (he : i p = 0) (a b : ℝ) :
    M.sp n v.1 (M.slot F m U f) a b ⊓ M.sp n v.1 (M.index F m U i) a b = ⊥ := by
  obtain ⟨H,hH,e⟩ := ((eventually_ge_atTop (b-a)).and
    (h.loss_eq (m := m) hF v hf hi hfit)).exists
  rw [he, mul_zero] at e
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [rk_bot]
  exact ((M.shift n).sp_inf_len_mono v.1 (M.slot F m U f) (M.index F m U i)
    (by rwa [sub_zero])).trans_eq e

end Full
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine
