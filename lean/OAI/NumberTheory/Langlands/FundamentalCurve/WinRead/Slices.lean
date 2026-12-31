module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadTangent
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber
public import OAI.NumberTheory.Langlands.BerthPPRank
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic

/-!
Projection ranks on a chamber slice.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open scoped Ac
open Filter Topology

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}

structure Slices (p : ℝ → WinRead S) : Prop where
  good (d) : (p d).Good d
  project {s t d} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : s + t ≤ d)
      {X Y : C} (f : Mor X Y) (R : S.pred X) :
    gap ((p d).map f ((p d).sp R ⊓ (p d).mark s X)) ((p d).mark (s + t) Y) =
      rk ((p t).map f ((p t).sp R))

open ArithmeticIntersections Arith in
theorem chamber_slices [RankQuotients.{0}] [ChamberGrade]
    {R : Arith} {v : Place R} (e : v.Eval) (s : Specialization v) [s.Good]
    {F : TFun C R.B} (f : S.Emb (R.wireOver F))
    (good : ∀ d, (chamber e s f d).Good d) :
    Slices (chamber e s f) where
  good := good
  project {a t d} ha ht hd {X Y} g x := by
    have wt : width (-t) 0 = t := by simp [width, ht]
    have wd : width (-d) 0 = d := by simp [width, (add_nonneg ha ht).trans hd]
    obtain ⟨T, i, k⟩ := e.exists_grade ha (show a + width (-t) 0 ≤ width (-d) 0 by rw [wt, wd]; exact hd)
    rw [gap_eq]
    change _ = (e.chamber (-t) 0).len ((e.chamber (-t) 0).map (F.map g) (e.atSp s _ _ (f x)))
    rw [← i.len_app, i.app_map, k.atSp, PP.Track.rankPP_len, PP.Track.length_val]
    erw [PP.Track.val_map, PP.Track.val_grade, PP.map_sup, sup_assoc,
      sup_eq_right.mpr (T.lo.stable (F.map g)), k.lo, k.hi, wt]
    rfl

variable {p : ℝ → WinRead S} {X Y : C}

theorem Good.mark_zero' {q : WinRead S} {d} (h : q.Good d) (X) : q.mark 0 X = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  simp [h.rk_mark, h.rk_top]

theorem Good.mark_birth {q : WinRead S} {d} (h : q.Good d) (X) : q.mark d X = ⊥ := by
  symm; exact eq_of_le_of_rk_ge bot_le (by simp [h.rk_mark])

namespace Slices

variable (h : Slices p)
include h

private theorem dbl (f : Mor X Y) (R : S.pred X) {t} (ht : 0 ≤ t) :
    2 * rk ((p t).map f ((p t).sp R)) ≤ rk ((p (t + t)).map f ((p (t + t)).sp R)) := by
  rw [two_mul]
  nth_rw 1 [← h.project (s := t) ht ht le_rfl]
  rw [(h.good _).mark_birth, gap, inf_bot_eq, RankPP.rk_bot, sub_zero, ← h.project le_rfl ht (show 0 + t ≤ t + t by gcongr),
    zero_add, (h.good _).mark_zero', inf_top_eq, gap]
  rw [add_comm, sub_add, sub_le_self_iff]
  apply sub_nonneg.mpr
  exact rk_mono (le_inf ((p _).map_mono f inf_le_left)
    (((p _).map_mono f inf_le_right).trans (((p _).mark t).stable f)))

omit h in
private theorem double {g : ℝ → ℝ} (dbl : ∀ t, 0 ≤ t → 2 * g t ≤ g (t + t)) {x d}
    (l : Tendsto (fun t => g t / t) (𝓝[>] 0) (𝓝 x)) (hd : 0 < d) :
    d * x ≤ g d := by
  rw [mul_comm, ← le_div_iff₀ hd]
  have t : Tendsto (fun n : ℕ => d / 2^n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)), .of_forall fun n => by
        show 0 < d / 2^n; positivity⟩
  refine le_of_tendsto' (l.comp t) fun n => ?_
  change g (d / 2^n) / (d / 2^n) ≤ g d / d
  induction n with
  | zero => simp
  | succ n ih =>
    apply le_trans _ ih
    rw [pow_succ, ← div_div, div_div_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [mul_comm]
    simpa only [add_halves] using dbl (d / 2^n / 2) (by positivity)

theorem dim {H : S.Sub} {r} (k : Tangent p H r) {d} (hd : 0 ≤ d)
    (f : Mor X Y) (R : S.pred X) :
    d * rk (S.map f (r R)) ≤ rk ((p d).map f ((p d).sp R)) := by
  rcases hd.eq_or_lt with he | hd
  · rw [← he, zero_mul]
    exact RankPP.rk_nonneg ..
  exact double (fun _ => h.dbl f R) (k.term_rk ((PPTerm.var R).map f) id) hd

variable {R : S.pred (bip X Y)} (fn : ∀ d, 0 ≤ d → (p d).IsFn ((p d).sp R))
include fn

private theorem age {s d} (hs : 0 ≤ s) (hd : s ≤ d) :
    (p d).sp R ⊓ (p d).mark s _ =
      (p d).sp R ⊓ (p d).pre bip.fst ((p d).mark s X) := by
  let e := (p d).mark s
  let A := (p d).sp R ⊓ e _
  let B := (p d).sp R ⊓ (p d).pre bip.fst (e X)
  have lef := e.stable (bip.fst (Y := Y) (X := X))
  have dom : rk ((p d).dom A) = rk (e X) := by
    have z := h.project hs (sub_nonneg.mpr hd) (add_sub_cancel ..).le bip.fst R
    rw [add_sub_cancel, (h.good _).mark_birth, gap, inf_bot_eq,
      RankPP.rk_bot, sub_zero] at z
    refine z.trans ?_
    unfold e
    rw [← RawPP.dom, (fn _ (sub_nonneg.mpr hd)).1]
    rw [(h.good _).rk_top, (h.good _).rk_mark]
    simp [hs, hs.trans hd]
  have ab : A ≤ B := inf_le_inf_left _ (((p d).map_le_iff).mp lef)
  apply eq_of_le_of_rk_ge ab
  rw [← (p d).rk_mulVal_add_dom B, ← (p d).rk_mulVal_add_dom A, dom]
  apply add_le_add
  · refine rk_mono (le_trans ((p d).pre_mono _ (show B ≤ _ from inf_le_left)) ?_)
    exact (fn d (hs.trans hd)).2.le.trans bot_le
  · exact rk_mono (((p d).map_le_iff).mpr inf_le_right)

theorem carry {s d} (hs : 0 ≤ s) (hd : s ≤ d) :
    (p d).image ((p d).sp R) ((p d).mark s X) ≤ (p d).mark s Y := by
  rw [RawPP.image, ← h.age fn hs hd]
  exact ((p d).map_mono _ inf_le_right).trans (((p d).mark s).stable _)

theorem grade {s t d} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : s + t ≤ d) :
    gap ((p d).image ((p d).sp R) ((p d).mark s X)) ((p d).mark (s + t) Y) =
      rk ((p t).ran ((p t).sp R)) := by
  rw [RawPP.image, ← h.age fn hs ((le_add_of_nonneg_right ht).trans hd)]
  exact h.project hs ht hd _ _

end Slices
end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
