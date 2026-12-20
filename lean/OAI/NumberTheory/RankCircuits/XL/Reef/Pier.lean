module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Tangent
public import OAI.NumberTheory.RankCircuits.XL.Reef.Ledge
import OAI.NumberTheory.RankCircuits.Analytic.HW.Model

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {q : Nat.Primes}
variable {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]}

abbrev shoal (W : WeierstrassCurve ℤ_[q]) := W.map PadicInt.toZMod
abbrev pond (W : WeierstrassCurve ℤ_[q]) := W.map (algebraMap _ ℚ_[q])

/-- A consequence of minimality. -/
def Tight (W : WeierstrassCurve ℤ_[q]) :=
  ∀ c : VariableChange ℚ_[q], (c.u : ℚ_[q]) = q.val →
    ¬ WeierstrassCurve.IsIntegral ℤ_[q] (c • pond W)

def Hosts (E : WeierstrassCurve ℚ) (W : WeierstrassCurve ℤ_[q]) :=
  ∃ c : VariableChange ℚ_[q], c • spread E ℚ_[q] = pond W

lemma Hosts.elliptic [E.IsElliptic] (h : Hosts E W) : (pond W).IsElliptic := by
  obtain ⟨c,e⟩ := h
  rw [← e]; infer_instance

lemma Hosts.act (h : Hosts E W) (c : VariableChange ℤ_[q]) : Hosts E (c • W) := by
  obtain ⟨d,e⟩ := h
  refine ⟨c.map (algebraMap _ _) * d, ?_⟩
  rw [mul_smul,e,pond,map_variableChange]

lemma Tight.act (h : Tight W) (c : VariableChange ℤ_[q]) (hc : c.u = 1) :
    Tight (c • W) := by
  intro d hd
  rw [pond,← map_variableChange,← mul_smul]
  exact h _ (by simp [VariableChange.mul_def,VariableChange.map,hc,hd])

/-- The local shape of a model, and its Euler data. -/
def Shape (W : WeierstrassCurve ℤ_[q]) (g : Prop) (a : ℤ) :=
  ((shoal W).IsElliptic ∧ g ∧ a = echo (shoal W)) ∨
  (Hinge (shoal W) ∧ (shoal W).c₄ ≠ 0 ∧ ¬g ∧ a = pitch (shoal W)) ∨
  (Flat (shoal W) ∧ ¬g ∧ a = 0)

def Pier (E : WeierstrassCurve ℚ) (q : Nat.Primes) (g : Prop) (a : ℤ) :=
  ∃ W : WeierstrassCurve ℤ_[q], Hosts E W ∧ Tight W ∧ Shape W g a

namespace Pier

lemma bad {g a} (h : Pier E q g a) (hg : ¬g) : |a| ≤ 1 := by
  obtain ⟨W,-,-,hs⟩ := h
  rcases hs with ⟨-,e,-⟩ | ⟨-,-,-,rfl⟩ | ⟨-,-,rfl⟩
  · exact (hg e).elim
  · unfold pitch; split <;> decide
  · decide

lemma hasse {g a} (h : Pier E q g a) : a^2 ≤ 4 * (q.val : ℤ) := by
  by_cases hg : g
  · obtain ⟨W,-,-,hs⟩ := h
    rcases hs with ⟨he,-,rfl⟩ | ⟨-,-,hn,-⟩ | ⟨-,hn,-⟩
    · exact echo_hasse _
    · exact (hn hg).elim
    · exact (hn hg).elim
  · have hq : (1:ℤ) < q.val := by exact_mod_cast q.prop.one_lt
    nlinarith [abs_le.mp (bad h hg)]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

private lemma valq : valuation ℚ_[q] (maximalIdeal ℤ_[q]) q.val < 1 := by
  have h : (q.val : ℤ_[q]) ∈ IsLocalRing.maximalIdeal ℤ_[q] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span rfl
  rw [← map_natCast (algebraMap ℤ_[q] ℚ_[q])]
  exact (valuation_lt_one_iff_mem _ _).mpr h

private lemma tight (D : WeierstrassCurve ℚ_[q]) [D.IsElliptic] [D.IsMinimal ℤ_[q]] :
    Tight (D.integralModel ℤ_[q]) := by
  intro c hc
  have e : pond (D.integralModel ℤ_[q]) = D := D.baseChange_integralModel_eq _
  rw [e]
  intro hi
  have hmax : (valuation_Δ_aux ℤ_[q] (c • D)).val ≤
      (valuation_Δ_aux ℤ_[q] ((1 : VariableChange ℚ_[q]) • D)).val :=
    (IsMinimal.val_Δ_maximal (W := D)).le hi
  rw [one_smul,valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ,map_mul,map_pow,Units.val_inv_eq_inv_val,map_inv₀,hc] at hmax
  let v := valuation ℚ_[q] (maximalIdeal ℤ_[q])
  have hv : 0 < v D.Δ := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr D.isUnit_Δ.ne_zero)
  have hq : 0 < v q.val := pos_iff_ne_zero.mpr
    ((map_ne_zero v).mpr (Nat.cast_ne_zero.mpr q.prop.ne_zero))
  have hs : 1 < (v q.val)⁻¹ ^ 12 :=
    one_lt_pow₀ ((one_lt_inv₀ hq).mpr valq) (by decide)
  exact (lt_mul_of_one_lt_left hv hs).not_ge hmax

section
variable (D : WeierstrassCurve ℚ_[q]) [D.IsMinimal ℤ_[q]]
local notation "U" => integralModel ℤ_[q] D
local notation "D₀" => shoal U

private lemma reduce :
    (D.reduction ℤ_[q]).map PadicInt.residueField.toRingHom = D₀ := by
  rw [reduction,WeierstrassCurve.map_map,← PadicInt.toZMod_eq_residueField_comp_residue]

private lemma cardD :
    Nat.card (D.reduction ℤ_[q]).toAffine.Point = Nat.card (Pt D₀) := by
  rw [HW.VC.point_card_congr PadicInt.residueField,reduce]
  rfl

private lemma good : D.HasGoodReduction ℤ_[q] ↔ (D₀).IsElliptic := by
  rw [hasGoodReduction_iff_isElliptic_reduction,← reduce,isElliptic_iff,isElliptic_iff,
    map_Δ,isUnit_iff_ne_zero,isUnit_iff_ne_zero,_root_.map_ne_zero]

private lemma cval :
    valuation ℚ_[q] (maximalIdeal ℤ_[q]) D.c₄ = 1 ↔ (D₀).c₄ ≠ 0 := by
  rw [← integralModel_c₄_eq ℤ_[q] D,valuation_eq_one_iff_notMem,
    ← reduce,map_c₄,_root_.map_ne_zero,reduction,map_c₄,Ne,IsLocalRing.residue_eq_zero_iff]
  rfl

private lemma mult (hn : ¬D.HasGoodReduction ℤ_[q]) :
    D.HasMultiplicativeReduction ℤ_[q] ↔ (D₀).c₄ ≠ 0 := by
  rw [← cval]
  rcases D.hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction ℤ_[q] with
    h|h|h
  · exact (hn h).elim
  · exact iff_of_true h h.multiplicativeReduction
  · exact ⟨fun m => m.multiplicativeReduction,fun e => (h.additiveReduction.ne e).elim⟩

private lemma split_test (hm : D.HasMultiplicativeReduction ℤ_[q]) :
    D.HasSplitMultiplicativeReduction ℤ_[q] ↔ (fork D₀).Splits := by
  have t : D.HasSplitMultiplicativeReduction ℤ_[q] ↔
      (fork (D.reduction ℤ_[q])).Splits := by
    rw [reduction,← fork_map]
    exact ⟨fun h => h.splitMultiplicativeReduction,fun h => ⟨h⟩⟩
  rw [t,← reduce,← fork_map]
  constructor
  · exact fun h => h.map _
  · intro h
    have h' := h.map PadicInt.residueField.symm.toRingHom
    rwa [Polynomial.map_map,
      show RingHom.comp _ _ = RingHom.id _ from DFunLike.ext _ _
        (fun x => PadicInt.residueField.symm_apply_apply x),
      Polynomial.map_id] at h'

end

private lemma lift (x : ZMod q.val) : ∃ x' : ℤ_[q], PadicInt.toZMod x' = x :=
  ⟨x.val, (map_natCast _ _).trans (ZMod.natCast_zmod_val _)⟩

open scoped Classical in
private lemma bad_shape (hh : Hosts E W) (ht : Tight W) (hd : (shoal W).Δ = 0) :
    Pier E q False
      (if (shoal W).c₄ = 0 then 0 else if (fork (shoal W)).Splits then 1 else -1) := by
  obtain ⟨x,y,h⟩ := Hinge.locate _ hd
  obtain ⟨r,hr⟩ := lift x
  obtain ⟨t,ht'⟩ := lift y
  let W' := move W r t
  have hh' : Hosts E W' := hh.act _
  have hu : Tight W' := ht.act _ rfl
  have e : shoal W' = move (shoal W) x y := by
    rw [shoal,map_move,hr,ht']
  split
  next hc =>
    obtain ⟨a,ha⟩ := h.can_flatten (by rw [move_c₄,hc])
    obtain ⟨s,hs⟩ := lift a
    refine ⟨leanBy W' s,hh'.act _,hu.act _ rfl,.inr (.inr ⟨?_,id,rfl⟩)⟩
    rw [shoal,map_leanBy,hs]
    change Flat (leanBy (shoal W') a)
    rwa [e]
  next hc =>
    refine ⟨W',hh',hu,.inr (.inl ?_)⟩
    rw [e, move_c₄]
    exact ⟨h,hc,id, if_congr (h.fork_splits hc) rfl rfl⟩

open Polynomial
open scoped Classical

private lemma shape_at (E : WeierstrassCurve ℚ) [E.IsElliptic] (q : Nat.Primes) :
    ∃ g a, Pier E q g a ∧
      HW.lp E q = 1 - C a * X + C (if g then (q.val : ℤ) else 0) * X^2 := by
  let D := (E.baseChange ℚ_[q]).minimal ℤ_[q]
  let W := integralModel ℤ_[q] D
  have : D.IsElliptic := by unfold D minimal baseChange; infer_instance
  have ht : Tight W := tight D
  have eh : spread E ℚ_[q] = E.baseChange ℚ_[q] :=
    congrArg E.map (Subsingleton.elim ..)
  have hh : Hosts E W :=
    ⟨(exists_isMinimal ℤ_[q] (E.baseChange ℚ_[q])).choose, by
      rw [eh]
      exact (D.baseChange_integralModel_eq _).symm⟩
  rw [HW.lp,localPolynomial,HW.res_card]
  by_cases hg : D.HasGoodReduction ℤ_[q]
  · refine ⟨True,echo (shoal W), ⟨W,hh,ht,.inl ⟨(good D).mp hg,trivial,rfl⟩⟩,?_⟩
    rw [ite_eq_left hg,cardD,ite_eq_left trivial]
    rfl
  have hd : (shoal W).Δ = 0 :=
    of_not_not (fun h => hg ((good D).mpr
      ((shoal W).isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr h))))
  refine ⟨False,_,bad_shape hh ht hd, ?_⟩
  rw [ite_eq_right hg,ite_eq_right id,map_zero,zero_mul,add_zero]
  by_cases hc : (shoal W).c₄ = 0
  · have nm : ¬D.HasMultiplicativeReduction ℤ_[q] := (mult D hg).not.mpr (not_not.mpr hc)
    have ns : ¬D.HasSplitMultiplicativeReduction ℤ_[q] := fun _ => nm inferInstance
    rw [ite_eq_left hc,map_zero,zero_mul,sub_zero,ite_eq_right ns,ite_eq_right nm]
  have hm := (mult D hg).mpr hc
  rw [ite_eq_right hc,ite_eq_left hm]
  by_cases hs : (fork (shoal W)).Splits
  · rw [ite_eq_left hs,ite_eq_left ((split_test D hm).mpr hs),map_one,one_mul]
  · rw [ite_eq_right hs,ite_eq_right ((split_test D hm).not.mpr hs),map_neg,map_one,
      neg_mul,one_mul,sub_neg_eq_add]

private lemma coeff_quad (a b : ℤ) :
    (1 - C a * X + C b * X^2).coeff 2 = b := by
  norm_num only [coeff_add,coeff_sub,coeff_C_mul,coeff_one,coeff_X,coeff_X_pow]
  simp

open Filter in
theorem exists_atlas (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ A : Classic.Atlas,
      (∀ q, Pier E q (A.good q) (A.trace q)) ∧
      ∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q := by
  choose g a h e using shape_at E
  have ho : ∀ᶠ q in cofinite, g q := by
    obtain ⟨W,hw,c,he⟩ := HW.exists_short E
    filter_upwards [HW.eventually_lp hw.2.2.2 c he] with q hq
    have hc := congrArg (fun f : ℤ[X] => f.coeff 2) ((e q).symm.trans hq)
    rw [coeff_quad, coeff_quad] at hc
    by_contra hn
    rw [ite_eq_right hn] at hc
    exact (Nat.cast_ne_zero.mpr q.prop.ne_zero) hc.symm
  exact ⟨⟨g,a,ho,fun q => hasse (h q),fun q => bad (h q)⟩,h,e⟩

end Pier
end OAI.NumberTheory.RankCircuits.XL.Reef
