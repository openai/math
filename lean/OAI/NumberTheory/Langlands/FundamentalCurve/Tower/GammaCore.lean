module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GammaReal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.TensorPP.TripleLaws
import OAI.NumberTheory.Langlands.WireSys.Triple
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Transfer of unary section laws
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith WireSys Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {X Y : B.R.N} {w v : ℝ}

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [ActiveTapeAPI] [KernelAPI] [HaveTiltTrick]

namespace Active

variable {y : J} (e : T.Active y) [e.Valid] (A : T.Atlas) [A.Valid]

omit [KernelAPI] [HaveTiltTrick] in
theorem gamma_source_good : (e.atlas A).label.source.Good e.tower.sample 1 := by
  let := e.tower_valid
  let := e.atlas_valid A
  exact (e.atlas A).isTape.source_good

theorem rank_Γ (hw : 0 ≤ w) (p : (T.prod J).pred X) :
    rk (A.Γ y hw p) = A.tape.mult * (e.F.bundle X).degree.capacity (e.cut p) w := by
  rw [Atlas.Γ, RankPP.rk_map_hom, ← e.rk_cut₂, e.cut₂_sections]
  exact (e.gamma_source_good A).sectionLaws.rk_sections hw (e.core p)

end Active

namespace GammaProof

variable (A : T.Atlas) [A.Valid] (y : J) (hw : 0 ≤ w)

theorem sections_const {p : (T.prod J).pred X} (hp : (T.const y).mem p) :
    A.sections y hw p = (T.prod J).ten.cyl _ p := by
  let e := T.active y
  apply e.cut₂_injective
  rw [e.cut₂_sections, e.cut₂_cyl]
  exact (e.gamma_source_good A).sectionLaws.sections_clear hw (e.neutral_bundle X)
    ((e.clear_iff p).mpr hp)

theorem of_const {p : (T.prod J).pred X} (hp : (T.const y).mem p) :
    A.Γ y hw p = (T.prod J).ten.lcyl _ p := by
  rw [Atlas.Γ, sections_const A y hw hp]
  rfl

theorem sections_inf (p q : (T.prod J).pred X) :
    A.sections y hw (p ⊓ q) = A.sections y hw p ⊓ A.sections y hw q := by
  let e := T.active y
  apply e.cut₂_injective
  rw [e.cut₂_inf, e.cut₂_sections, e.cut₂_sections, e.cut₂_sections, e.cut_inf]
  exact (e.gamma_source_good A).sectionLaws.sections_inf hw (e.core p) (e.core q)

theorem inf (p q : (T.prod J).pred X) :
    A.Γ y hw (p ⊓ q) = A.Γ y hw p ⊓ A.Γ y hw q := by
  rw [Atlas.Γ, sections_inf, PP.map_hom_inf]
  rfl

theorem sections_iInf {ι : Sort*} (p : ι → (T.prod J).pred X) :
    A.sections y hw (⨅ i, p i) = ⨅ i, A.sections y hw (p i) := by
  let e := T.active y
  apply e.cut₂_injective
  simp only [e.cut₂_iInf, e.cut₂_sections, e.cut_iInf]
  exact (e.gamma_source_good A).sectionLaws.sections_iInf hw (e.neutral_bundle X)
    (fun i => e.core (p i))

theorem iInf {ι : Sort*} (p : ι → (T.prod J).pred X) :
    A.Γ y hw (⨅ i, p i) = ⨅ i, A.Γ y hw (p i) := by
  rw [Atlas.Γ, sections_iInf]
  exact ((T.prod J).iso (tBraid ..)).map_iInf _

theorem sInf (s : Set ((T.prod J).pred X)) :
    A.Γ y hw (sInf s) = ⨅ p ∈ s, A.Γ y hw p := by
  rw [sInf_eq_iInf, iInf]
  exact iInf_congr fun _ => iInf ..

theorem sections_pre (f : Mor X Y) (q : (T.prod J).pred Y) :
    A.sections y hw ((T.prod J).pre f q) = (T.prod J).pre (f ▷ₐ _) (A.sections y hw q) := by
  let e := T.active y
  apply e.cut₂_injective
  rw [e.cut₂_sections, e.cut₂_pre_wr, e.cut₂_sections, e.cut_pre]
  exact (e.gamma_source_good A).sectionLaws.sections_pull hw (e.core q)
    (e.neutral_bundle X) (e.integral_fiber f)

theorem pre (f : Mor X Y) (q : (T.prod J).pred Y) :
    A.Γ y hw ((T.prod J).pre f q) = (T.prod J).pre (_ ◁ₐ f) (A.Γ y hw q) := by
  rw [Atlas.Γ, sections_pre]
  exact (T.prod J).map_hom_pre _ _ (tBraid_nat f _) _

theorem sections_rad (h : w ≤ v) (r : Nat.Primes) (p : (T.prod J).pred X) :
    A.sections y hw p = (T.prod J).pre (X ◁ₐ A.rad r hw (hw.trans h))
      (A.sections y (hw.trans h) p) := by
  let e := T.active y
  let A' := e.atlas A
  let : A'.Valid := e.atlas_valid A
  have hr : r ∈ A'.tape.uses := by rw [A'.uses]; trivial
  apply e.cut₂_injective
  rw [e.cut₂_sections, e.cut₂_pre_wl, e.cut₂_sections, e.fiber_rad]
  exact ((e.gamma_source_good A).pair (e.gamma_source_good A)).pull_sections hw (hw.trans h)
    (Eventually.of_forall <| fun f z =>
      (A'.labelValid.kernel_rad_pull A'.tapeValid hr hw h (f.right z)).symm)
    (e.core p)

theorem rad (h : w ≤ v) (r : Nat.Primes) (p : (T.prod J).pred X) :
    (T.prod J).pre (A.rad r hw (hw.trans h) ▷ₐ X) (A.Γ y (hw.trans h) p) = A.Γ y hw p := by
  symm
  rw [Atlas.Γ, sections_rad A y hw h r]
  exact (T.prod J).map_hom_pre _ _ (tBraid_nat _ _) _

theorem cyl [ChargeTensorAPI] (Y) (p : (T.prod J).pred X) :
    A.Γ y hw ((T.prod J).ten.cyl Y p) = (T.prod J).ten.cyl12 Y (A.Γ y hw p) := by
  symm
  let r := (T.prod J).rankCyl12 (X := A.wire hw) (Y := X) Y
  change r _ = _
  apply eq_of_le_of_rk_ge
  · rw [A.le_Γ]
    intro ε hε
    have hm := r.scale_nonneg
    have hm' : 0 < r.scale + 1 := by linarith
    filter_upwards [(A.le_Γ y hw p _).mp le_rfl _ (div_pos hε hm')] with f hf z
    have hh : r (A.hatch y hw (T.actAt y z p) (f.right z)) =
        A.hatch y hw (T.actAt y z ((T.prod J).ten.cyl Y p)) (f.right z) := by
      unfold Atlas.hatch
      rw [SupHomClass.map_sup, Emb.app_cyl]
      simp only [r, rankCyl12_apply, TensorPP.cyl12_lcyl, TensorPP.cyl12_cyl]
    rw [← hh, RankHom.gap_apply]
    refine (mul_le_mul_of_nonneg_left (hf z) hm).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ f.mass_nonneg
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hm').mpr (by linarith)
  · let e := T.active y
    have hm : r.scale = (e.F.bundle Y).rank := by
      unfold r
      rw [rankCyl12_scale, ← rk_top, ← e.rk_cut, e.cut_top, Sb.rk_top]
      rfl
    rw [RankHom.rk_apply, e.rank_Γ, e.rank_Γ, ← e.capacity_cut₂, e.cut₂_cyl,
      (e.neutral_bundle Y).capacity_tRight, hm, mul_left_comm]

theorem lcyl [ChargeTensorAPI] (X) (q : (T.prod J).pred Y) :
    A.Γ y hw ((T.prod J).ten.lcyl X q) = (T.prod J).ten.cyl13 X (A.Γ y hw q) := by
  rw [TensorPP.lcyl, PP.map_hom, pre, cyl]
  exact ((T.prod J).map_hom ((IsoA.refl _).tensor (tBraid ..)) _).symm

end GammaProof
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
