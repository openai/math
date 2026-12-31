module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PairCut
public import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Sections in realizations; tape-first section criterion
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith WireSys Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {X Y : B.R.N} {w v : ℝ}

theorem Realization.fiber_rad (e : T.Realization J)
    (A : T.Atlas) [A.Valid] (r : Nat.Primes) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    e.fiber.map (A.rad r hw hv) = (e.atlas A).tape.radTG r w v := rfl

namespace Active

variable [ActiveTapeAPI] [B.Valid] [T.Valid] [SecondCountableTopology T.K] {y : J}
    (e : T.Active y) [e.Valid] (A : T.Atlas) [A.Valid]

theorem cut₂_sections (hw : 0 ≤ w) (p : (T.prod J).pred X) :
    e.cut₂ (A.sections y hw p) =
      (e.atlas A).label.source.sections e.tower.sample w (e.F.bundle X) (e.cut p) :=
  e.cut_sections ..

theorem cut₂_Γ (hw : 0 ≤ w) (p : (T.prod J).pred X) :
    e.cut₂ (A.Γ y hw p) = (tBraid _ _).hom.push
      ((e.atlas A).label.source.sections e.tower.sample w (e.F.bundle X) (e.cut p)) := by
  rw [Atlas.Γ, e.cut₂_map_braid, e.cut₂_sections]
  rfl

theorem cut₂_test_one (hw : 0 ≤ w) (p : (T.prod J).pred X) (f : Profile T.K) :
    e.cut₂ (A.test y hw p f 1) =
      Sb.boxPlus (e.cut p) ((e.atlas A).label.kernel w f) := by
  rw [Atlas.test, actAt_one, Emb.id_app, Profile.right_one, e.cut₂_sup, e.cut₂_cyl,
    e.cut₂_lcyl, e.cut_kernel]
  rfl

end Active

namespace Atlas

variable (A : T.Atlas) [A.Valid] (y : J) (hw : 0 ≤ w)

theorem braid_test (p : (T.prod J).pred X) (f z) :
    (T.prod J).map (tBraid _ _).hom (A.test y hw p f z) =
      A.hatch y hw (T.actAt y z p) (f.right z) := by
  rw [test, PP.map_sup, TensorPP.braid_lcyl]
  rfl

theorem braid_test_one (p : (T.prod J).pred X) (f) :
    (T.prod J).map (tBraid _ _).hom (A.test y hw p f 1) =
      A.hatch y hw p f := by
  rw [braid_test, actAt_one, Emb.id_app, Profile.right_one]

variable [T.ProductLaws]

/-- Criterion in the product directly from section tests. -/
theorem le_Γ (p : (T.prod J).pred X) (q : (T.prod J).pred (A.wire hw ⊗ₒ X)) :
    q ≤ A.Γ y hw p ↔
    ∀ ε > (0 : ℝ), ∀ᶠ f in Profile.thin T.K, ∀ z,
      gap q (A.hatch y hw (T.actAt y z p) (f.right z)) ≤ f.mass * ε := by
  have hm := A.tapeValid.mult_pos
  constructor
  · intro h ε hε
    filter_upwards [A.isSection_sections y hw p _ (div_pos hε hm)] with f hf z
    apply (gap_mono_left h _).trans
    rw [← braid_test, Γ, RankPP.gap_map_hom]
    refine (hf z).trans_eq ?_
    rw [mul_comm _ f.mass, mul_assoc, mul_div_cancel₀ _ hm.ne']
  · intro h
    rw [← (T.prod J).map_hom_inv (tBraid X _) q, Γ, PP.map_hom_le_iff]
    refine (A.sections_greatest y hw p).2 ?_
    intro ε hε
    filter_upwards [h _ (mul_pos hm hε)] with f hf z
    rw [← (T.prod J).gap_map_hom (tBraid ..), PP.map_hom_inv, braid_test,
      mul_comm _ f.mass, mul_assoc]
    exact hf z

theorem Γ_leak (p : (T.prod J).pred X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in Profile.thin T.K, gap (A.Γ y hw p) (A.hatch y hw p f) ≤ f.mass * ε := by
  filter_upwards [(A.le_Γ y hw p _).mp le_rfl ε hε] with f hf
  simpa only [actAt_one, Emb.id_app, Profile.right_one] using hf 1

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
