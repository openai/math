module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Side

/-!
# Matching the two sides

Normalize functional equations and cut to finitely many places. Continue
across the center line.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

noncomputable section

open _root_.NumberField EulerData Filter Set

variable {F : Type} [Field F] [NumberField F]

variable {ι : Type} [Fintype ι]
variable {X Y : Side F ι} {S T : Finset (FinPlace F)} {e : Place F → MerUnits}

abbrev rhs := Ici ((1 : ℝ) / 2)
abbrev lhs := Iic ((1 : ℝ) / 2)

structure Match (S T : Finset (FinPlace F)) (X Y : Side F ι) (e : Place F → MerUnits) :
    Prop where
  data (i) : Y.D i = (X.D i).bar
  shift (i) : Y.t i = -X.t i
  right (v) : On rhs (X.Z v)
  dual (v) : On rhs (Y.Z v)
  stronger (v) (hv : v ∈ S) : On univ (X.Z (.finite v))
  fe (v) : (Y.J v).reflect 1 = ↑(e v) * X.J v
  e_ord (v s) : (e v).ord s = 0
  e_vp (v) : Mer.IsVerticalPoly ↑(e v)⁻¹
  subset : S ⊆ T
  plain (v) (hv : v ∉ places T) : X.J v = 1 ∧ e v = 1
  total (s) : (∏ v ∈ places T, ‖e v s‖) =
    ∏ i, (X.D i).conductor ^ ((1 : ℝ) / 2 - (s + (X.t i : ℂ)).re)

namespace EpsilonLaw
variable {D : EulerData F} {γ ε : Place F → MerUnits}

lemma ord (h : EpsilonLaw D γ ε) (v : Place F) (s : ℂ) : (ε v).ord s = 0 := by
  rw [MerUnits.ord_eq_zero_iff, ← norm_pos_iff]
  obtain ⟨C, hC, hv⟩ := h.norm v
  rw [hv]
  positivity

lemma vp_inv (h : EpsilonLaw D γ ε) (v : Place F) : Mer.IsVerticalPoly ↑(ε v)⁻¹ := by
  obtain ⟨C, hC, hv⟩ := h.norm v
  intro a b
  let k (x : ℝ) := (C ^ ((1 : ℝ) / 2 - x))⁻¹
  have hk : Continuous k :=
    (continuous_const.rpow (continuous_const.sub continuous_id') fun _ => Or.inl hC.ne').inv₀
      fun _ => (Real.rpow_pos_of_pos hC _).ne'
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hk.continuousOn
  refine .of_bounded (C := M) ?_
  filter_upwards [verticalEnd_mem (Icc a b)] with s hs
  rw [MerUnits.val_apply, MerUnits.inv_apply, norm_inv, hv]
  exact hM (mem_image_of_mem k hs)

lemma total_on (h : EpsilonLaw D γ ε) (U : Finset (Place F)) (hu : ∀ v ∉ U, ε v = 1) (s : ℂ) :
    (∏ v ∈ U, ‖ε v s‖) = D.conductor ^ ((1 : ℝ) / 2 - s.re) := by
  rw [← h.total s]
  symm
  apply finprod_eq_prod_of_mulSupport_subset
  exact fun v hv => Classical.byContradiction fun hn => hv (show ‖ε v s‖ = 1 by simp [hu v hn])

end EpsilonLaw

section
variable {γ ε : ι → Place F → MerUnits}

lemma match_gamma (he : ∀ i, EpsilonLaw (X.D i) (γ i) (ε i))
    (hd : ∀ i, Y.D i = (X.D i).bar) (ht : ∀ i, Y.t i = -X.t i) (v : Place F) :
    (∏ i, (γ i v).translate (X.t i)) =
      (∏ i, (ε i v).translate (X.t i)) * (X.loc v)⁻¹ * (Y.loc v).reflect 1 := by
  simp only [Side.loc, Side.G, ← Finset.prod_inv_distrib, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(he i).gamma, hd, ht, div_eq_mul_inv]
  simp only [map_mul, map_inv, MerUnits.translate_reflect, MerUnits.reflect_translate,
    Complex.ofReal_neg, sub_eq_add_neg]
  ac_rfl

lemma LocalLaws.match_pair {η : Place F → ℂ}
    (h : LocalLaws S X.D X.t γ X.Z Y.Z η)
    (he : ∀ i, EpsilonLaw (X.D i) (γ i) (ε i))
    (hd : ∀ i, Y.D i = (X.D i).bar) (ht : ∀ i, Y.t i = -X.t i) :
    ∃ T e, Match S T X Y e := by
  let u (v) : ℂˣ := Units.mk0 (η v) (norm_pos_iff.mp (by rw [h.phase]; norm_num))
  let e (v) := MerUnits.const (u v) * ∏ i, (ε i v).translate (X.t i)
  obtain ⟨T, hT, hout⟩ := exists_cutoff (h.good.and
    (eventually_all.mpr fun i => (he i).cofinite)) S
  refine ⟨T, e, hd, ht, h.right, h.dual, h.stronger, ?_, ?_, ?_, hT, ?_, ?_⟩
  · intro v
    rw [Side.J, map_mul, h.fe, match_gamma he hd ht, Side.J]
    unfold e
    simp only [map_mul, MerUnits.val_reflect, MerUnits.val_inv, MerUnits.val_const,
      map_inv₀, u, Units.val_mk0]
    have hy : Mer.reflect 1 (Y.loc v) ≠ 0 :=
      MerUnits.val_ne_zero ((Y.loc v).reflect 1)
    field_simp [hy, MerUnits.val_ne_zero]
  · intro v s
    simp [e, fun i => (he i).ord]
  · intro v
    unfold e
    rw [mul_inv, ← Finset.prod_inv_distrib, map_mul, ← map_inv, MerUnits.val_const, map_prod]
    refine (Mer.isVerticalPoly_const _).mul (.prod fun i _ => ?_)
    rw [← map_inv]
    exact ((he i).vp_inv v).translate _
  · intro v hv
    obtain ⟨⟨hu, hz⟩, hv⟩ := hout v hv
    constructor
    · change X.Z v = ↑(X.loc v) at hz
      rw [Side.J, hz, ← map_mul, mul_inv_cancel, map_one]
    · have : u v = 1 := Units.ext hu
      simp [e, this, hv]
  · intro s
    have hn (v) : ‖e v s‖ = ∏ i, ‖ε i v (s + X.t i)‖ := by
      unfold e
      rw [MerUnits.const_mul_apply, norm_mul, show (u v : ℂ) = η v from rfl,
        h.phase, one_mul, MerUnits.prod_apply, norm_prod]
      · rfl
      · simp [fun i => (he i).ord]
    simp_rw [hn]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ => (he i).total_on _ (fun v hv => (hout v hv).2 i) _

end

lemma Side.regular_right (hr : ∀ v, On rhs (X.Z v)) (hg : ∀ i, Good S (X.D i)) :
    X.Regular S rhs where
  good := hg
  reg v z hz := by
    rw [Side.J]
    refine mul_mem ((hr v).reg _ hz) (MerUnits.val_mem_Reg.mpr ?_)
    rw [MerUnits.ord_inv, neg_nonneg, loc, G, MerUnits.ord_prod]
    exact Finset.sum_nonpos fun i _ => by rw [MerUnits.ord_translate]; exact ord_localFactor_nonpos ..
  finite v := by
    refine (hr _).vp.mul (.of_global ?_)
    rw [loc, G, ← Finset.prod_inv_distrib, map_prod]
    refine .prod fun i _ => ?_
    rw [← map_inv]
    exact (vp_inv_roots v.one_lt_q _).translate _
  arch v := (hr _).vp
  stronger v _ := hr _

namespace Match
variable (h : Match S T X Y e)
include h

lemma dual_plain (v : Place F) (hv : v ∉ places T) : Y.J v = 1 := by
  have he := congrArg (Mer.reflect 1) (h.fe v)
  simpa [(h.plain v hv).1, (h.plain v hv).2] using he

lemma fe_back (v : Place F) :
    X.J v = ↑(e v)⁻¹ * (Y.J v).reflect 1 := by
  rw [h.fe, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

lemma fe_Z (v : Place F) :
    X.Z v = ↑(e v)⁻¹ * ↑(X.loc v * ((Y.loc v).reflect 1)⁻¹) * (Y.Z v).reflect 1 := by
  conv => lhs; rw [Side.Z_eq, h.fe_back, Side.J]
  simp only [map_mul, MerUnits.val_reflect, map_inv, map_inv₀]
  ac_rfl

lemma ratio (hr : GammaRatio) (w : InfinitePlace F) :
    Mer.IsVerticalPoly ↑(X.loc (.infinite w) * ((Y.loc (.infinite w)).reflect 1)⁻¹) := by
  simp only [Side.loc, Side.G, localFactor_infinite]
  rw [map_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, map_prod]
  refine .prod fun i _ => ?_
  have hp : Mer.IsVerticalPoly (↑((((X.D i).localInfinite w) /
      (((X.D i).bar.localInfinite w).reflect 1)).translate (X.t i))) :=
    (hr.infinite (X.D i) w).translate _
  rw [h.data, h.shift, MerUnits.reflect_translate, Complex.ofReal_neg, ← sub_eq_add_neg]
  rwa [div_eq_mul_inv, map_mul, map_inv, MerUnits.translate_reflect] at hp

lemma regular (hr : GammaRatio) (hg : ∀ i, Good S (X.D i)) :
    X.Regular S univ ∧ Y.Regular S rhs := by
  have hx := Side.regular_right h.right hg
  have hy := Side.regular_right (S := S) h.dual fun i => by rw [h.data]; exact (hg i).bar
  have hm : MapsTo ((1 : ℂ).re - ·) lhs rhs := by
    intro x hx
    change x ≤ 1 / 2 at hx
    change 1 / 2 ≤ 1 - x
    linarith
  have hu : rhs ∪ lhs = univ := by simp [lhs, rhs]
  refine ⟨⟨hg, ?_, ?_, ?_, h.stronger⟩, hy⟩
  · intro v z hz
    rw [← hu] at hz
    rcases hz with hz|hz
    · exact hx.reg v z hz
    · rw [h.fe_back]
      exact mul_mem (MerUnits.val_mem_Reg.mpr (by simp [h.e_ord]))
        ((Mer.reflect_mem_Reg ..).mpr (hy.reg v _ (hm hz)))
  · intro v
    rw [← hu]
    refine (hx.finite v).union ?_
    rw [h.fe_back]
    exact VP.mul (.of_global (h.e_vp _)) ((hy.finite v).reflect _ hm)
  · intro v
    rw [← hu]
    refine (hx.arch v).union ?_
    rw [h.fe_Z]
    exact VP.mul (.of_global ((h.e_vp _).mul (h.ratio hr _))) ((hy.arch v).reflect _ hm)

end Match

end
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
