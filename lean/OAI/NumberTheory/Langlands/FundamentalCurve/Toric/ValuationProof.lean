module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Desk.DeskTwist
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SectorTwist
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.OC.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Check
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.LocalLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.TwoEnds
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Cross
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Budget.BudgetDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BudgetPatch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Truncated windows force distinct valuations at r
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp OC ArithmeticIntersections
open scoped Ac

namespace Desk
variable (D : Desk) {a : ℝ} {U : D.Cut a}

section
variable [RawAPI] [WinAPI] [Arith.HaveCanSpec]

/-- Return near the identity excludes both end packets. -/
private lemma not_end (ha : 4 ≤ a) (cheap : D.Cheap a U)
    {x : (⊥ : LField) × (⊥ : LField)} (hx : x = (0, -1) ∨ x = (1, 0))
    (k : U ≤ jet D.r a x 2) : False := by
  let v := botPrime D.p
  let z := (D.B.place ⊥ v.toPlace).canSpec
  let t := 1 / 10^13 * D.R * a
  let u := 1 / 10^8 * a
  have hu : 0 ≤ u := by unfold u; linarith
  have ht : 0 < t := mul_pos (mul_pos (by norm_num) D.pos) (by linarith)
  obtain ⟨p,e,hp,hd⟩ : ∃ p, pairMap (castV v) p = pairMap (algebraMap _ _) x ∧
      irr p = ⊤ ∧ IsUnit (detB p (1,1)) := by
    rcases hx with rfl|rfl
    · refine ⟨(0,-1),?_,?_,?_⟩ <;> simp [pairMap,irr_eq_top,detB]
      exact ⟨0,-1,by simp⟩
    · refine ⟨(1,0),?_,?_,?_⟩ <;> simp [pairMap,irr_eq_top,detB]
      exact ⟨1,0,by simp⟩
  have he :
      z.sp (-t) 0 (D.E a) U ⊓ z.sp (-t) 0 (D.E a) ((D.H a).pkt idSite u) = ⊥ := by
    apply bot_unique
    apply le_trans (inf_le_inf (z.sp_mono _ _ _ k) le_rfl)
    have o : idSite.Over ⊥ :=
      Toric.Site.over_ofDyad.mpr Toric.DyadRoot.over_one
    rw [pkt_jet D.r o, xy_id, sp_jet D.r v _ _ e hp,
      sp_jet D.r v _ _ (p' := (1,1)) (by simp [pairMap]) (irr_eq_top.mpr ⟨1,0,by simp⟩)]
    exact ((vView D.r v _ _).disjoint_jet (by norm_num) hu hd (by unfold u; linarith)).le
  have c := (close_iff (v := D.B.place ⊥ v.toPlace) (A := D.E a)
    (t := t) U ((D.H a).pkt idSite u)).mp cheap.close
  unfold sp at c
  rw [he,z.rk_sp,Arith.rk_sb_bot] at c
  exact c.not_gt (mul_pos (by norm_num)
    (mul_pos (mul_pos (D.B.prime D.p).weight_pos
      ((show 0 < 0 - -t by linarith).trans_le (le_max_left ..))) cheap.pos))

private lemma find_point (ha : 4 ≤ a) (cheap : D.Cheap a U)
    (K : GField) (y : Option K) (k : D.atJet a U K y) : ∃ x ≠ (0 : K), y = some x := by
  have miss (t) (ht : t = (0, -1) ∨ t = (1,0)) :
      pairMap (LField.incl (bot_le (a := K.toLField))) t ≠ coords y := by
    intro e
    apply D.not_end ha cheap ht
    rwa [← jet_incl D.r (K := K.toLField) bot_le, e]
  cases y with
  | none => exact (miss _ (.inl rfl) (by simp [pairMap,coords])).elim
  | some y =>
    refine ⟨_, ?_, rfl⟩
    rintro rfl
    exact miss _ (.inr rfl) (by simp [pairMap,coords])

end

private def mid (a b d : ℝ) (K : LField) :=
  D.r.map (bin D.s a) (bin D.s b) (slideM D.s a b (midF (K := K) D.s d))

private def alt (a b d : ℝ) {K : LField} (w : Side) (x : K) :=
  D.r.map (bin D.s a) (bin D.s b) (slideM D.s a b (altF D.s w x d))

variable [TwistAPI] [AxesAPI] [RawAPI]
  {K : LField} {x : K} {b d : ℝ}

private lemma mid_budget (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (D.T a).Budget (D.T b) (D.mid a b d K) (D.toll d) := by
  rw [← zero_add (D.toll d)]
  exact (D.traced ha).budget (D.traced hb) paid_mid.adm
    (paid_mid.integral D.r _ _).budget (fun g => mid_reach hd (D.mulRay g))

private def altFee (w : Side) (d : ℝ) (g : D.G) :=
  D.mulRay g * (w.power * d) + |D.mulRay g| * 4

private lemma alt_budget [PathAPI] (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (w : Side) (hx : x ≠ 0) (v : Place K) :
    ∃ E, (D.T a).Budget (D.T b) (D.alt a b d w x)
      (E + Arith.manyTwist D.S.v (D.altFee w d)) ∧
        E.Split (D.B.place K v) (altBill w x d v) := by
  have p := paid_alt (s := D.s) (a := a) (b := b) w hx hd
  refine ⟨_,(D.traced ha).budget (D.traced hb) p.adm (p.pay D.r _ _)
    (fun g => alt_reach w hd (D.mulRay g)),?_⟩
  simpa only [coeff_cheque _ p.fin] using (D.r.split (cheque D.s (altBill w x d)) v)

omit [TwistAPI] [AxesAPI] in
private lemma same_mid (hx : x ≠ 0) (hd : 0 ≤ d)
    (j : U ≤ jet D.r a (1,x) 2) (w : Side) :
    U.incl ≫ₐ D.mid a b d K = U.incl ≫ₐ D.alt a b d w x := by
  have h : U ≤ (D.mid a b d K - D.alt a b d w x).ker :=
    j.trans ((gView D.r K).mid_agrees paid_mid.adm (paid_alt w hx hd).adm hx)
  rw [← sub_eq_zero, ← Mor.seq_sub]
  exact (Mor.range_le_ker_iff ..).mp (by rwa [Sb.range_incl])

omit [TwistAPI] [AxesAPI] in
private lemma inject_mid (hx : x ≠ 0) (hd : 0 ≤ d) (j : U ≤ jet D.r a (1,x) 2)
    (he : 2 + 2 * (2 + d) ≤ a) (hb : a - 2 * d = b) :
    (U.incl ≫ₐ D.mid a b d K).Monic := by
  have z : U ⊓ (D.mid a b d K).ker = ⊥ :=
    bot_unique ((inf_le_inf j le_rfl).trans_eq
      ((gView D.r K).mid_good paid_mid.adm hx hd he hb))
  rw [← U.range_incl] at z
  have k := congrArg U.incl.pull z
  rwa [Mor.pull_inf, Mor.pull_range, top_inf_eq, Mor.pull_bot, U.incl_monic.ker,
    ← Mor.ker_seq, ← Mor.monic_iff_ker] at k

omit [TwistAPI] [AxesAPI] [RawAPI] in
private lemma wt_bound (cheap : D.Cheap a U)
    {f : Mor U.obj (D.T b).gen} (mf : f.Monic)
    (n : (D.T b).Neutral) {E : D.B.R.Twist}
    (h : cheap.rational.subbundle.Budget (D.T b) f E) :
    -(Amp.beta * D.R * a) ≤ E.deg := by
  have c := cheap.cheap
  have r : D.B.R.rank (f.push ⊤).obj = D.B.R.rank U.obj :=
    ((len _).sb_push_monic mf ⊤).trans ((len _).sb_top _)
  have k := h.d_push ⊤
  rw [mf.ker, top_inf_eq, Arith.Bundle.d_bot, add_zero, r, Arith.Bundle.d_top,
    ← cheap.rational.d_eq_subbundle] at k
  exact (mul_le_mul_iff_left₀ cheap.pos).mp <|
    EReal.coe_le_coe_iff.mp <| c.trans (k.trans <| add_le_of_nonpos_left (n.nonpos _))

variable [PathAPI] [SectorTwist]

private lemma finance (cheap : D.Cheap a U)
    (hx : x ≠ 0) (hd : 0 ≤ d) (j : U ≤ jet D.r a (1,x) 2)
    (he : 2 + 2 * (2 + d) ≤ a) (z : D.G → ℝ)
    (cost : ∀ (i) (v : AbovePrime K D.S.r), D.fee d i ≤ z i ∨
      ∃ w, D.altFee w d i + altBill w x d v.1.toPlace ≤ z i) :
    -(Amp.beta * D.R * a) ≤ (Arith.manyTwist D.S.v z).deg := by
  let b := a - 2 * d
  have hb : 0 ≤ b := by unfold b; linarith
  have ha : 0 ≤ a := by linarith
  apply D.wt_bound cheap (D.inject_mid hx hd j he (rfl : a - 2*d = b)) (D.translation hb).neutral
  have hi : cheap.rational.subbundle.Budget (D.T a) U.incl 0 :=
    Arith.Bundle.budget_zero.mpr ⟨_,cheap.rational.subbundle_map⟩
  have h := hi.seq (D.mid_budget (K := K) ha hb hd)
  rw [zero_add,toll] at h
  have g := D.B.groups_prime K D.S.r
  apply h.patch_rectangle D.good.groups.coprime g.coprime
    (fun t => (SectorTwist.const D.good.groups t).trans (SectorTwist.const g t).symm)
  intro i v
  rcases cost i v with k | ⟨w,k⟩
  · exact ⟨_,0,0,by rwa [zero_add],Arith.Twist.split_zero, (add_zero _).trans_le k⟩
  obtain ⟨E,t,s⟩ := D.alt_budget ha hb hd w hx v.1.toPlace
  exact ⟨_,_,_,by rw [D.same_mid hx hd j w]; simpa only [zero_add] using hi.seq t,s,k⟩

omit [TwistAPI] [AxesAPI] [RawAPI] [PathAPI] [SectorTwist] in
private lemma alt_price (i : D.G) (v : AbovePrime K D.S.r) (d : ℝ) (x : K) :
    let l := Real.log (v.1.toPlace.abv x)
    ∃ w, D.altFee w d i + altBill w x d v.1.toPlace =
      D.fee d i - |D.mulRay i - l| * d + (|D.mulRay i| * 4 + 2 * |l|) := by
  intro l
  have e : archFee 1 v.1.toPlace = 0 := rfl
  rcases le_total l (D.mulRay i) with h | h
  · refine ⟨.left, ?_⟩
    rw [altBill,altFee,e,fee,abs_of_nonneg (sub_nonneg.mpr h),Side.power,
      show Side.left.bill _ x = l from rfl]
    push_cast; ring
  · refine ⟨.right, ?_⟩
    rw [altBill,altFee,e,fee,abs_of_nonpos (sub_nonpos.mpr h),Side.power,
      show Side.right.bill _ x = -l from by rw [Side.bill,Side.ratio,map_inv₀,Real.log_inv],
      abs_neg]
    push_cast; ring

private lemma near_ratio (hx : x ≠ 0)
    (h : ∀ C : ℝ, ∃ m ≥ C, ∃ U, D.Cheap m U ∧ U ≤ jet D.r m (1,x) 2)
    (i : D.G) :
    ∃ v : AbovePrime K D.S.r,
      |D.mulRay i - Real.log (v.1.toPlace.abv x)| ≤ Nat.card D.G * D.R := by
  classical
  by_contra! k
  let t := (Nat.card D.G : ℝ)
  have tp : 0 < t := Nat.cast_pos.mpr Nat.card_pos
  obtain ⟨C,c⟩ := Finite.exists_le (fun v : AbovePrime K D.S.r =>
    |D.mulRay i| * 4 + 2 * |Real.log (v.1.toPlace.abv x)|)
  obtain ⟨m,M,U,cheap,j⟩ := h (max 12 (C / (t * D.R / 8)))
  obtain ⟨mp,mc⟩ := max_le_iff.mp M
  -- Monomial windows of constant width (dropped width m − 6).
  let d := (m-6)/2
  have dm : m / 4 ≤ d := by unfold d; linarith
  have dp : 0 < d := by unfold d; linarith
  have e : 2 + 2 * (2 + d) ≤ m := by unfold d; linarith
  let save := t * D.R * d / 2
  have guard : C ≤ save := by
    have a := (div_le_iff₀ (div_pos (mul_pos tp D.pos) (by norm_num))).mp mc
    refine a.trans ?_
    unfold save
    calc
      _ = t * D.R * (m/4) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left dm (mul_pos tp D.pos).le) (by norm_num)
  let z := D.fee d - Pi.single i save
  have deg : (Arith.manyTwist D.S.v z).deg = -(D.R * d / 2) := by
    unfold z save
    rw [map_sub,Arith.Twist.deg_sub,← toll,D.toll_free,Arith.manyTwist_single,
      Arith.Place.deg_twist,D.good.weight]
    change 0 - 1/t * _ = _
    field_simp
    ring
  have bad : (Arith.manyTwist D.S.v z).deg < -(Amp.beta * D.R * m) := by
    rw [deg]; unfold Amp.beta
    linarith only [mul_pos D.pos (show 0 < m by linarith only [mp]),
      mul_le_mul_of_nonneg_left dm D.pos.le]
  refine bad.not_ge (D.finance cheap hx dp.le j e z ?_)
  intro i' v
  by_cases eq : i' = i
  · subst i'
    obtain ⟨w,we⟩ := D.alt_price i v d x
    right
    refine ⟨w, ?_⟩
    rw [we]
    unfold z
    rw [Pi.sub_apply,Pi.single_eq_same]
    have b : 2 * save ≤ |D.mulRay i - Real.log (v.1.toPlace.abv x)| * d := by
      unfold save
      rw [show 2 * (_ / 2) = t * D.R * d by ring]
      exact mul_le_mul_of_nonneg_right (k v).le dp.le
    linarith only [c v,b,guard]
  · left; simp [z,Pi.single_eq_of_ne eq]

end Desk

theorem proveWindowAPI [RawAPI] [PathAPI] [WinAPI] [AxesAPI]
    [Arith.HaveCanSpec] [SectorTwist] [TwistAPI] : WindowAPI where
  sizes D K y h := by
    obtain ⟨a,ha,U,c,j⟩ := h 4
    obtain ⟨x,hx,rfl⟩ := D.find_point ha c K y j
    refine ⟨x,hx,rfl,?_⟩
    choose v k using D.near_ratio (K := K.toLField) hx h
    let f := fun v : AbovePrime K D.S.r => v.1.toPlace.abv x
    change Nat.card D.G ≤ (Set.range f).ncard
    rw [← Nat.card_coe_set_eq]
    have := (Set.finite_range f).to_subtype
    refine Nat.card_le_card_of_injective
      (fun i : D.G => (⟨f (v i), v i, rfl⟩ : Set.range f)) ?_
    intro i j e
    have e' : f (v i) = f (v j) := congrArg (fun t : Set.range f => t.val) e
    by_contra hn
    apply (D.sep i j hn).not_ge
    rw [two_mul]
    apply (abs_sub_le _ (Real.log (f (v i))) _).trans
    apply add_le_add (k i)
    rw [abs_sub_comm,e']
    exact k j
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
