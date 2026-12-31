module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.Bounds
public import OAI.NumberTheory.Langlands.PolygonMore

import OAI.NumberTheory.Langlands.Pure
import OAI.NumberTheory.Langlands.FinPlace.LabelFiber
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.PolygonGrades
import OAI.NumberTheory.Langlands.Extensions.Multiset.Adjacent
import OAI.NumberTheory.Langlands.Extensions.Multiset.MajorizedBy.Contact
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.SubquotAPI
import OAI.NumberTheory.Langlands.SizeMore
import OAI.NumberTheory.Langlands.WeilNumber
import OAI.NumberTheory.Langlands.CoefficientIntegral
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Ties and monodromy
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Extensions
open Multiset WeilDegree

namespace Tied
variable {L H : Multiset ℝ} {a b : ℕ} (t : Tied L H a b)
include t

private lemma interval {k} (hk : a ≤ k) (hk' : k < b) : L.orderStat k = L.orderStat a :=
  (orderStat_mono hk (hk'.trans_le t.le)).antisymm' (by
    rw [t.eq]; exact orderStat_mono (by omega) ((Nat.sub_lt (by omega) (by decide)).trans_le t.le))

variable (h : L.MajorizedBy H)
include h

private lemma low {k} (hk : a ≤ k) (hk' : k ≤ b) : L.lowSum k = H.lowSum k := by
  rcases t.touch with ⟨k',h₁,h₂,h₃⟩ | ht
  · exact h.contact_interval h₁ h₂ t.le (fun _ => t.interval) h₃ hk hk'
  · exact ht k hk hk'

private lemma eq' {k} (hk : a ≤ k) (hk' : k < b) : H.orderStat k = L.orderStat a := by
  rw [← t.interval hk hk']
  exact (h.orderStat_ge_of_contact (t.low h hk hk'.le)).antisymm
    (h.orderStat_le_of_contact (t.low h (by omega) hk'))

end Tied

namespace Polygon

open Analysis.Langlands ArithmeticGeometry.Langlands

private lemma last_interval {R : Type} [LinearOrder R] [Zero R]
    {s : Multiset R} {a b n : ℕ} (hc : s.card = n)
    (hw : a ≤ b) (he : b ≤ n)
    (h : ∀ k, a ≤ k → k < b → s.orderStat k = s.orderStat a) :
    s.lastN (n-a) = s.lastN (n-b) + replicate (b-a) (s.orderStat a) := by
  rw [lastN,lastN,hc,min_eq_left (Nat.sub_le _ _),min_eq_left (Nat.sub_le _ _),
    Nat.sub_sub_self (hw.trans he),Nat.sub_sub_self he, show n-a = b-a + (n-b) by omega,
    tabulate_add, add_comm]
  refine congrArg₂ _ (tabulate_congr fun k _ => ?_) ?_
  · rw [show a + (b-a + k) = b + k by omega]
  · refine (eq_replicate_card.mpr ?_).trans (by rw [card_tabulate])
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_tabulate.mp hx
    exact h _ (by omega) (by omega)

private lemma split_roots {R : Type} {s : Multiset R} {f : R → ℝ} {L H : Multiset ℝ}
    {a b n : ℕ} (e : s.map f = L) (hc : L.card = n) (t : Tied L H a b) :
    s.filter (fun x => f x ∈ L.lastN (n - a)) =
    s.filter (fun x => f x ∈ L.lastN (n - b)) +
    s.filter (fun x => f x = L.orderStat a) := by
  subst n
  rw [t.right.lastN_eq_filter ((Nat.zero_le a).trans_lt t.lt) t.le, ← t.eq]
  rw [← filter_add_not (fun x => L.orderStat a < f x) (s.filter _), filter_filter, filter_filter]
  refine congrArg₂ _ (filter_congr (fun x hx => ?_)) (filter_congr (fun x hx => ?_))
  all_goals
    have hm : f x ∈ L := by rw [← e]; exact mem_map_of_mem _ hx
    rw [t.left.mem_last_iff (t.lt.trans_le t.le) hm]
  · rw [mem_filter]
    exact ⟨fun h => ⟨hm,h.1⟩,fun h => ⟨h.2,h.2.le⟩⟩
  · rw [not_lt, le_antisymm_iff]

variable [PeriodRings] [LocalWDData] [GeoAPI] [LocalWDTheory]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {v : FinPlace F}
  {g : LocalWeil v.Comp} {i : QpBar p →+* ℂ} {a b : ℕ}
  (hx : X.Geometric) (hg : deg g = 1)
  (t : Tied (X.wdExponents v g i) X.meanHT a b)
  (hb : HodgeBounds X v g i)

local notation "L" => X.wdExponents v g i

include hx hb t

private lemma tie_ht (τ : F →+* QpBar p) {j : ℕ} (h₁ : a ≤ j) (h₂ : j < b) :
    (X.ht τ).orderStat a = (X.ht τ).orderStat j := by
  have hj : j < X.dim := (h₂.trans_le t.le).trans_eq (card_exp i hx)
  have hm : X.meanHT.orderStat a = X.meanHT.orderStat j :=
    (t.eq' hb.complex le_rfl t.lt).trans (t.eq' hb.complex h₁ h₂).symm
  unfold FRep.meanHT at hm
  have he := orderStat_eq_of_orderMean_eq (fun _ _ => by rw [card_map,hx.ht_card])
    h₁ hj hm (Finset.mem_univ τ)
  rw [← hx.ht_card τ] at hj
  rw [orderStat_map _ Int.cast_mono (h₁.trans_lt hj), orderStat_map _ Int.cast_mono hj] at he
  exact_mod_cast he

variable [GlobalWeightMonodromy]
include hg

omit t in
public lemma projective_of_contact (im : HodgeImage X)
    {w : ℚ} (hp : X.FactorsArith w) (hn : (X.wd v).N = 0)
    {k} (hk : 0 < k) (hk' : k < X.dim)
    (he : (L).lowSum k = X.meanHT.lowSum k) :
    X.ProjectivelyFinite := by
  have hc : (L).card = X.dim := card_exp i hx
  have c (j : ℕ) (hj : j < X.dim) : (L).orderStat j = w / 2 := by
    have hm := orderStat_mem (hc.symm ▸ hj : j < (L).card)
    generalize (L).orderStat j = z at hm ⊢
    rw [exponents_pure i hg (pure hx hp)] at hm
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hm
    rw [(X.wd v).grade_zero_of_N hn hj]; simp
  have tl : Tied L X.meanHT 0 X.dim :=
    ⟨by omega,hc.ge,fun h => absurd h (by omega),fun _ h => absurd h (by omega),
      (c _ (by omega)).trans (c _ (by omega)).symm, Or.inl ⟨k,hk,hk',he⟩⟩
  refine im.proj.mpr fun τ => ⟨(X.ht τ).orderStat 0, ?_⟩
  rw [← hx.ht_card τ]
  refine eq_replicate_card.mpr fun x hx' => ?_
  obtain ⟨j,hj,rfl⟩ := mem_iff_orderStat.mp hx'
  exact (tie_ht hx tl hb τ (Nat.zero_le j) (by rwa [← hx.ht_card τ])).symm

open IntermediateField _root_.NumberField

omit [PeriodRings] [GeoAPI] [LocalWDData] [LocalWDTheory] [GlobalWeightMonodromy] hx hg hb t in
private lemma finOrder {x : QpBar p} (hw : HasAllNorm x 1)
    (hp : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (P : QpBar p →+* QpBar ℓ), ‖P x‖ ≤ 1) :
    IsOfFinOrder x := by
  let K := ℚ⟮x⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional hw.1.isIntegral
  have : NumberField K := @NumberField.mk _ _ _ this
  let y : K := ⟨x,mem_adjoin_simple_self ℚ x⟩
  have hy : HasAllNorm y 1 := (hasAllNorm_map_iff K.val).mp hw
  have hi : IsIntegral ℤ y := (isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).mp
    (isIntegral_of_padic_le_one hw.1 hp)
  obtain ⟨n,hn,e⟩ := Embeddings.pow_eq_one_of_norm_eq_one K ℂ hi (fun f => (hy.map f).norm)
  apply isOfFinOrder_iff_pow_eq_one.mpr
  exact ⟨n, by omega, congrArg Subtype.val e⟩

private lemma div {x y} (hx' : x ∈ (X.wd v).r.roots g)
    (hy : y ∈ (X.wd v).r.roots g)
    (ex : complexExp v.q i x = (L).orderStat a)
    (ey : complexExp v.q i y = (L).orderStat a) :
    IsOfFinOrder (x / y) := by
  obtain ⟨wx,hwx⟩ := roots_weil hx hg x hx'
  obtain ⟨wy,hwy⟩ := roots_weil hx hg y hy
  apply finOrder
  · have hr := hwx.div hwy
    rw [← hwx.complexExp_weil v.one_lt_q i, ← hwy.complexExp_weil v.one_lt_q i, ex, ey,
      div_self (Real.rpow_pos_of_pos (by exact_mod_cast zero_lt_one.trans v.one_lt_q) _).ne'] at hr
    exact hr
  intro ℓ _ P
  by_cases hv : v.p.val = ℓ
  · have adj := (hb.slopes hv P).paired
    have eq := @Paired.adjacent _ _ _ _ _ _ _ _ _ adj a (t.lt.trans_le t.le)
      (t.low hb.complex le_rfl t.lt.le) (t.low hb.complex (by omega) t.lt)
    have nx := hwx.ne_zero_of_weil v.one_lt_q
    have ny := hwy.ne_zero_of_weil v.one_lt_q
    refine le_of_eq ((padSlope_eq_zero_iff (q := (v.q : ℝ)) P (by exact_mod_cast v.one_lt_q)
      (div_ne_zero nx ny)).mp ?_)
    rw [div_eq_mul_inv,padSlope_mul _ _ nx (inv_ne_zero ny),padSlope_inv,
      eq hx' ex,eq hy ey,add_neg_cancel]
  · rw [map_div₀, norm_div, unit_elsewhere positiveIntegral hx hv hg P hx',
      unit_elsewhere positiveIntegral hx hv hg P hy, div_one]

omit t hb [GeoAPI] [LocalWDTheory] in
private lemma mono (D : WD (QpBar p) (LocalWeil v.Comp))
    (hd : 0 < D.r.dim)
    (h : ∀ x ∈ D.r.roots g, x ∈ (X.wd v).r.roots g ∧ complexExp v.q i x = (L).orderStat a) :
    D.N = 0 := by
  have nil := D.nil_bound (D.grades_majorized g hg (complexExp v.q i) (fun x hm j => by
    obtain ⟨_,hw⟩ := roots_weil hx hg x (h x hm).1
    rw [show q (LocalWeil v.Comp) = v.q from v.resCard_comp]
    have hn : (v.q : QpBar p) ≠ 0 := by exact_mod_cast (zero_lt_one.trans v.one_lt_q).ne'
    rw [complexExp_mul _ _ (zpow_ne_zero _ hn) (hw.ne_zero_of_weil v.one_lt_q),
      complexExp_zpow,complexExp_base _ _ v.one_lt_q,mul_one]))
  let E := (D.r.roots g).map (complexExp v.q i)
  have pos : 0 < E.card := by rwa [card_map,FRep.card_roots]
  have c (j) (hj : j < E.card) : E.orderStat j = (L).orderStat a := by
    obtain ⟨x,hx,e⟩ := mem_map.mp (orderStat_mem hj)
    exact e.symm.trans (h x hx).2
  rw [c _ (Nat.sub_lt pos (by decide)), c 0 pos, sub_self] at nil
  simpa using nil

variable [LocalWDExteriorAPI] [InvariantLift] [LocalAvatar] [LocalReciprocity]

attribute [local instance] PEmbedding.fintype
public lemma ties
    (pot : v.p.val = p → ∀ Y : FRep (QpBar p) (AbsGal v.Comp),
      Y.LocalGeometric → 0 < Y.dim →
      (∀ x ∈ Y.localWD.r.roots g, ∀ y ∈ Y.localWD.r.roots g, IsOfFinOrder (x / y)) →
      ∀ w : PEmbedding p v.Comp → ℤ,
      (∀ τ, Y.localHT τ = replicate Y.dim (w τ)) →
      (∀ x ∈ Y.localWD.r.roots g,
        ‖x‖ = ‖(LocalWeil.classArith v.Comp g : v.Comp)‖ ^ (∑ᶠ τ, w τ)) →
      Y.Potentially (fun Z => Z.CrisTimesUnipotent)) :
    ∃ (ha : a ∈ X.contacts v g i) (hb : b ∈ X.contacts v g i),
      ∀ f : X.ContactFlag v g i,
        TiedPiece X v g i a b ((X.loc v).subquot (f.step ⟨a, ha⟩) (f.step ⟨b, hb⟩)) := by
  have hc : (L).card = X.dim := card_exp i hx
  have ab := t.lt
  have bdim := t.le.trans_eq hc
  let A : X.contacts v g i := ⟨a,ab.le.trans bdim,t.left,t.low hb.complex le_rfl ab.le⟩
  let B : X.contacts v g i := ⟨b,bdim,t.right,t.low hb.complex ab.le le_rfl⟩
  refine ⟨A.property,B.property,fun f => ?_⟩
  let Y := (X.loc v).subquot (f.step A) (f.step B)
  have e := (X.loc v).ses_subquot (f.anti (show A ≤ B from ab.le))
  have hA := (hx.loc v).sub (f.step A)
  have hy : Y.LocalGeometric := hA.of_subquotient e.isSubquotient_right
  have d : Y.dim = b-a := by
    have hd := e.dim
    rw [f.dim,f.dim] at hd
    change X.dim - a = X.dim - b + Y.dim at hd
    omega
  have hd : 0 < Y.dim := d.symm ▸ Nat.sub_pos_of_lt ab
  have labels (τ : PEmbedding p v.Comp) :
      Y.localHT τ = replicate (b-a) (((X.loc v).localHT τ).orderStat a) := by
    have h := e.localHT hA τ
    rw [f.labels,f.labels] at h
    have eq := last_interval (s := (X.loc v).localHT τ)
      ((hx.loc v).localHT_card τ) ab.le bdim (fun j haj hjb => by
        rw [← X.ht_local]; exact (tie_ht hx t hb _ haj hjb).symm)
    exact add_left_cancel (h.symm.trans eq)
  have r := roots_ses e hA g
  have fc := (contact hx hg (fun h => (hb.slopes h _).paired)
    fun h _ => unit_elsewhere positiveIntegral hx h hg (RingHom.id _)).2 f
  rw [fc,fc] at r
  have roots := add_left_cancel (r.symm.trans (split_roots rfl hc t))
  have dv (x) (hx' : x ∈ Y.localWD.r.roots g) (y) (hy' : y ∈ Y.localWD.r.roots g) :
      IsOfFinOrder (x/y) := by
    rw [roots,mem_filter] at hx' hy'
    exact div hx hg t hb hx'.1 hy'.1 hx'.2 hy'.2
  refine ⟨d,roots,dv,mono hx hg _ (by rwa [hy.localWD_dim]) (by rw [roots]; exact fun _ => mem_filter.mp),
    labels,fun h => pot h Y hy hd dv (fun τ => ((X.loc v).localHT τ).orderStat a)
      (fun τ => by rw [d]; exact labels τ) fun x hx' => ?_⟩
  rw [roots,mem_filter] at hx'
  obtain ⟨_,hw⟩ := roots_weil hx hg x hx'.1
  refine balance_p v h g hg (fun τ => ((X.loc v).localHT τ).orderStat a) x
    (hw.ne_zero_of_weil v.one_lt_q) ?_
  rw [(hb.slopes h _).paired.adjacent (t.lt.trans_le t.le)
    (t.low hb.complex le_rfl t.lt.le) (t.low hb.complex (by omega) t.lt) hx'.1 hx'.2,
    FRep.fiberHT,orderStat_orderMean (fun _ _ => by rw [card_map,hx.ht_card]),
    v.expect_labelFiber]
  refine Finset.expect_congr rfl fun τ _ => ?_
  rw [v.labelFiberEquiv_id, ← FRep.ht_local]
  exact orderStat_map _ Int.cast_mono (by rw [hx.ht_card]; omega)

end Polygon
end OAI.NumberTheory.Langlands.WeightMonodromy
