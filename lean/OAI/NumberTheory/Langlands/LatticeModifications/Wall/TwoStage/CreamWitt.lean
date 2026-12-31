module

public import OAI.NumberTheory.Langlands.LatticeModifications.MerLens
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage.Cream

/-!
# Witt actors over soft sequences
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage

open Langlands

open scoped Ultra
open Filter Langlands.Witt Shape

section

variable {I : Type} {U : UFrame I} {G : Ground} {F : FieldOver G} (Z : TwoStage F U)

abbrev stirW (i : I) : WittVector G.p Z.cream →+* WittVector G.p F.K :=
  WittVector.map (Z.stir i).toRingHom

abbrev meldW : WittVector G.p Z.cream →+* WittVector G.p Z.W :=
  WittVector.map Z.meld.toRingHom

lemma stirW_joint {x y} (h : ∀ i, Z.stirW i x = Z.stirW i y) : x = y := by
  ext n i
  exact congrArg (WittVector.coeff · n) (h i)

lemma stirW_exists (x : I → WB G.p F.K) (h : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in U.f, ‖x i‖ ≤ Real.exp ε) :
    ∃ y, ∀ i, Z.stirW i y = (x i).witt := by
  have k (n) : (fun i => (x i).digit n) ∈ Z.cream :=
    (Z.mem_cream _).mpr fun c hc => (h _ (Real.log_pos hc)).mono fun i hi =>
      (WB.norm_le.mp hi n).trans_eq (Real.exp_log (zero_lt_one.trans hc))
  obtain ⟨y,hy⟩ := WittVector.exists_digit (p := G.p)
    (fun n => (⟨_,k n⟩ : Z.cream))
  refine ⟨y, fun i => WittVector.ext_digit fun n => ?_⟩
  rw [stirW, WittVector.map_digit, hy]
  rfl

lemma meldW_digit (x) (n) :
    Z.generic ((Z.meldW x).digit n) = U.cls fun i => (Z.stirW i x).digit n := by
  simp only [meldW, stirW, WittVector.map_digit]; exact Z.meld_generic _

lemma spec_meldW_zero (x) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ i in U.f, ∃ y : WB G.p F.K, Z.stirW i x = y.witt ∧ ‖y‖ ≤ Real.exp (-δ)) :
    WittVector.map Z.spec.toRingHom (Z.meldW x) = 0 := by
  refine WittVector.ext_digit fun n => ?_
  rw [WittVector.map_digit, WittVector.zero_digit]
  apply (Z.spec_zero _).mpr
  rw [Z.meldW_digit, F.faint_cls]
  refine ⟨_, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ), h.mono ?_⟩
  rintro i ⟨y,e,k⟩
  rw [e]
  exact WB.norm_le.mp k n

end

variable {I : Type} {U : UFrame I} {R : Roster} {S : Shape R}
  {F : FieldOver R.toGround} (Z : TwoStage F U)

lemma stir_change (x : I → S.Changes F.osc.WB)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, (x i).Pole ε) :
    ∃ y, ∀ i, Changes.map (Z.stirW i) y = Changes.map WB.witt (x i) := by
  refine Changes.assemble _ Z.stirW_joint _ (fun k => ?_) (fun k => ?_)
  · simp only [Changes.lens_map]
    exact Z.stirW_exists _ (fun _ hε => (h _ hε).mono fun _ hi => hi.lens k)
  · simp only [← map_inv, Changes.lens_map]
    exact Z.stirW_exists _ (fun _ hε => (h _ hε).mono fun _ hi => hi.inv.lens k)

lemma meld_change_spec {x y : S.Changes (WittVector R.p Z.cream)}
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ i in U.f, ∃ a b : S.Changes F.osc.WB,
      Changes.map (Z.stirW i) x = Changes.map WB.witt a ∧
      Changes.map (Z.stirW i) y = Changes.map WB.witt b ∧ a.Agrees b δ) :
    Changes.map (WittVector.map Z.spec.toRingHom) (Changes.map Z.meldW x) =
      Changes.map (WittVector.map Z.spec.toRingHom) (Changes.map Z.meldW y) := by
  refine Changes.ext_lens fun k => ?_
  simp only [Changes.lens_map]
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  apply Z.spec_meldW_zero _ hδ
  filter_upwards [h] with i hi
  obtain ⟨a,b,hx,hy,p⟩ := hi
  refine ⟨_,?_,p.lens k⟩
  rw [map_sub, ← Changes.lens_map, ← Changes.lens_map, hx, hy,
    Changes.lens_map, Changes.lens_map, map_sub]

lemma meld_change_digit (x : S.Changes (WittVector R.p Z.cream)) (k n) :
    Z.generic (((Changes.map Z.meldW x).lens k).digit n) =
      U.cls fun i => ((Changes.map (Z.stirW i) x).lens k).digit n := by
  simp only [Changes.lens_map, Z.meldW_digit]

lemma meld_change_eq {x : S.Changes (WittVector R.p Z.cream)}
    {y : S.Changes (WittVector R.p Z.W)}
    {a : I → S.Changes (WittVector R.p F.K)}
    (h : ∀ᶠ i in U.f, Changes.map (Z.stirW i) x = a i)
    (hy : ∀ k n, Z.generic ((y.lens k).digit n) = U.cls fun i => ((a i).lens k).digit n) :
    Changes.map Z.meldW x = y := by
  refine Changes.ext_lens fun k => WittVector.ext_digit fun n => Z.gen_inj ?_
  rw [Z.meld_change_digit, hy]
  ultra [h] with i e
  rw [e]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage
