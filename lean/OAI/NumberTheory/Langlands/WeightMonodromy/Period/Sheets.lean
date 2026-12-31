module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Launch
public import OAI.NumberTheory.Langlands.WeightMonodromy.PeriodBounds
public import OAI.NumberTheory.Langlands.ChosenFrobenius
public import OAI.NumberTheory.Langlands.AbsoluteIndices
import OAI.NumberTheory.Langlands.WD.Endpoints
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Scaled
import OAI.NumberTheory.Langlands.FRep.RangeBasic
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.FRep.IsContinuous.StableBasis
import OAI.NumberTheory.Langlands.FinPlace.Residue
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Sheets for geometric representations

At the coefficient prime use coordinates on WD; away use coordinates
on the global representation itself, with projection to the coinvariants.
This file combines the inputs into the estimates, given `LocalInputs`
and `Pipeline`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands Langlands

open Module _root_.Filter Langlands.LocalWeil Langlands.WeilDegree

variable [PeriodRings] [LocalWDData]

section
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] (C : LocalCheck)
    (X : FRep (QpBar p) (AbsGal K))

/-- Local inputs at p: norm-integrality here is only for the coefficient
valuation; via period argument we recover absolute integrality. -/
structure Here (hk : (resChar K).val = p) (g : LocalWeil K) : Prop where
  integral : ∀ x ∈ X.localWD.r.roots g, ‖x‖ ≤ 1
  frame {d : ℕ} (b : Basis (Fin d) (QpBar p) X)
      (c : Basis (Fin d) (QpBar p) X.localWD) :
    ∀ᶠ Z in chosen g, ∃ S : Finset (QpBar p),
    ∀ (R : Type) [NontriviallyNormedField R] [LocalFld R] [IsUltrametricDist R]
      (j : R →+* QpBar p), Isometry j → ↑S ⊆ Set.range j →
    ∀ (A : AbsGal Z.L → BoxMat d R) (Φ N : BoxMat d R),
      (∀ a, j.mapMatrix (A a) = X.toMatrix b (Z.i.galMap a)) →
      j.mapMatrix Φ = X.localWD.r.toMatrix c g →
      j.mapMatrix N = LinearMap.toMatrix c c X.localWD.N →
      C.check p (Z.i.comp (pClosure K p hk)) (absResDegree K * (deg g).toNat) A Φ N

structure LocalOutputs : Prop where
  dim : X.localWD.r.dim = X.dim
  here (hk : (resChar K).val = p) (g : LocalWeil K) (hg : 0 < deg g)
      (m : ℕ) (hm : ∀ τ i, i ∈ X.localHT τ → i ∈ Set.Icc 0 (m : ℤ)) :
    Here C X hk g
  away (hk : (resChar K).val ≠ p) :
    ∃ π : X →ₗ[QpBar p] X.localWD.coinv, Function.Surjective π ∧
      ∀ g x, π (X.ρ (toGalois K g) x) = X.localWD.coinv.ρ g (π x)
end

def LocalInputs (C : LocalCheck) : Prop :=
  ∀ {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal K)},
    X.LocalGeometric → LocalOutputs C X

section
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {v : FinPlace F} {g : LocalWeil v.Comp}

private def harbor (hp : (resChar v.Comp).val = p) (Z : Extension g) : Launch F p where
  L := Z.L
  base := Z.i.comp (pClosure v.Comp p hp)
  iso := Z.iso.comp (isometry_pClosure _ _ hp)
  loc := Z.i.comp v.loc
  f := absResDegree v.Comp * (deg g).toNat
  q_eq := by
    have h : (deg g).toNat = resDegree v.Comp Z.L :=
      (congrArg Int.toNat Z.resDegree_eq).symm.trans (Int.toNat_natCast _)
    rw [Z.i.base.local_resCard_eq Z.iso.continuous, resCard_eq_resChar_pow v.Comp,
      hp, h, pow_mul]

variable {C : LocalCheck} (lc : LocalInputs C) (ma : MoorAccess)
    {X : FRep (QpBar p) (AbsGal F)} (σ : AlgClosure ℚ →+* QpBar p)
    (hx : X.Geometric) (hs : X.Simple)
    (hg : 0 < deg g) (R : End (QpBar p) (X.wd v).coinv)
    {d : ℕ} (hd : X.dim = d)

omit [LocalWDData] in
include hx hd in
private lemma stable_basis :
    ∃ b : Basis (Fin d) (QpBar p) X, ∀ a, Stable b (X.ρ a) := by
  simp only [stable_iff_matrix]
  exact hx.isContinuous.exists_stable_basis (finBasisOfFinrankEq _ _ hd)

include lc ma hx hs hd hg

private lemma draw_here (he : X.Effective) (hp : (resChar v.Comp).val = p) :
    ∀ᶠ Z in chosen g, ∀ᶠ E in atTop, ∃ D : Draw X σ E d,
      D.Fits C (harbor hp Z) ∧ D.Supports ((X.wd v).coinv.ρ g) R := by
  have lo := lc (hx.loc v)
  have frame : Here C (X.loc v) hp g := by
    obtain ⟨m, hm⟩ := he.exists_htRange
    apply lo.here hp g hg m.toNat
    intro τ
    rw [← X.ht_local]
    exact hm.mono le_rfl (Int.self_le_toNat _) _
  let W := X.wd v
  have hw : W.r.dim = d := lo.dim.trans hd
  obtain ⟨b, hb⟩ := stable_basis hx hd
  obtain ⟨c₀, ht, hn⟩ := stable_pair (finBasisOfFinrankEq _ _ hw) (W.r.ρ g) W.N W.nilpotent
    frame.integral _ (by
      rw [← Int.toNat_of_nonneg hg.le, zpow_natCast, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..)) (W.relation g)
  let π := W.coinvProjection.toLinearMap
  obtain ⟨c, co, disp, adapt, st⟩ := adapt_display c₀ π W.coinvProjection_surjective R
  filter_upwards [frame.frame b c] with Z hz
  obtain ⟨S, hS⟩ := hz
  have hz (x) : π (W.N x) = 0 := (W.coinvProjection_eq_zero _).mpr ⟨x, rfl⟩
  have np : W.N ^ d = 0 := hw ▸ W.N_pow_dim
  filter_upwards [eventually_draw ma σ hx.isContinuous hs b hb (W.r.ρ g) W.N (W.coinv.ρ g)
    disp (W.coinvProjection.isIntertwining _ _ g) hz (st _ ht) (st _ hn) np S] with E e
  obtain ⟨D, hDb, hpr, hN, hsub⟩ := e
  refine ⟨D, ⟨fun _ => ⟨?_, ?_⟩, fun h => (h rfl).elim⟩,
    W, _, _, c, π, _, hpr, adapt⟩
  · apply fills_of_matrix D.s D.j hN
    have hker : π.ker = LinearMap.range W.N := Submodule.ext W.coinvProjection_eq_zero
    rw [← hker]; exact hpr.ker
  · apply hS _ D.j D.iso hsub _ _ _ _ hpr.φ hN
    intro a
    change D.i.mapMatrix (D.s.A ((Z.i.comp v.loc).galMap a)) = _
    rw [Draw.i, D.action, hDb, ClosureHom.comp_galMap_apply]
    rfl

private lemma draw (he : X.Effective) {p₀ : ℕ} [Fact p₀.Prime]
    (hp : (resChar v.Comp).val = p₀) :
    ∀ᶠ Z in chosen g, ∀ᶠ E in atTop, ∃ D : Draw X σ E d,
      D.Fits C (harbor hp Z) ∧ D.Supports ((X.wd v).coinv.ρ g) R := by
  by_cases h : p = p₀
  · subst p
    exact draw_here lc ma σ hx hs hg R hd he hp
  let Y := (X.wd v).coinv
  obtain ⟨π, ho, eq⟩ := (lc (hx.loc v)).away (hp ▸ Ne.symm h)
  obtain ⟨b₀, hb⟩ := stable_basis hx hd
  obtain ⟨b, co, disp, adapt, st⟩ := adapt_display b₀ π ho R
  have hb' (a) := st _ (hb a)
  let a := v.loc.galMap (toGalois _ g)
  have st₀ : Stable b 0 := fun i j => by simp
  have nd : d ≠ 0 := hd ▸ hs.dim_pos.ne'
  filter_upwards [chosen_inertia hg (X.wd v).openKer_coinv.eventually] with Z hZ
  filter_upwards [eventually_draw ma σ hx.isContinuous hs b hb' (X.ρ a) 0 (Y.ρ g)
    disp (eq g) (by simp) (hb' a) st₀ (zero_pow nd) ∅] with E e
  obtain ⟨D, hDb, hpr, -⟩ := e
  refine ⟨D, ⟨fun h' => (h h').elim, fun _ => ?_⟩,
    X, _, _, b, π, _, hpr, adapt⟩
  intro n u hu
  obtain ⟨w, rfl, hw⟩ := exists_lift_na (K := Z.L) u n
    (by rw [Int.cast_natCast]; exact congrArg Multiplicative.toAdd hu)
  have hw' : Y.ρ (Z.map w) = Y.ρ g ^ n := by
    have he : Y.ρ (Z.map (w / Z.w ^ n)) = 1 :=
      hZ _ (by rw [deg_div, deg_pow, Z.dw, deg_eq w, hw, mul_one, sub_self])
    have hm : Z.map Z.w = g := Z.mw
    rw [← div_mul_cancel w (Z.w ^ n), map_mul, map_mul, he, one_mul, map_pow, map_pow, hm]
  apply D.injective_mapMatrix
  change D.i.mapMatrix (proj D.s.co * D.s.A ((Z.i.comp v.loc).galMap (toGalois _ w))) = _
  rw [ClosureHom.comp_galMap_apply,
    ← toGalois_map Z.i Z.iso.continuous, map_mul, mapMatrix_proj,
    Draw.i, D.action, hDb, hpr.power, ← cut_matrix (b := b),
    X.toMatrix_apply, ← LinearMap.toMatrix_comp]
  refine congrArg _ (LinearMap.ext (fun x =>
    (hpr.cut_eq ((X.loc v).ρ (toGalois _ (Z.map w)) x) ((X.ρ a ^ n) x)).mpr ?_))
  rw [hpr.pow_step, eq]
  exact DFunLike.congr_fun hw' _

end

omit [PeriodRings] [LocalWDData] in
open IntermediateField in
private lemma mem_eventually (β : AlgClosure ℚ) :
    ∀ᶠ E : LField in atTop, β ∈ E.subfield :=
  (eventually_ge_atTop (⟨ℚ⟮β⟯, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)⟩ :
    LField)).mono fun _ h => h (mem_adjoin_simple_self _ _)

theorem derive_bounds {C : LocalCheck} (lc : LocalInputs C) (pipe : Pipeline C.accepts)
    (ma : MoorAccess) : PeriodBounds where
  bound {F _ _ p _ X σ _ α} hx hs he hb v hv g hg x hx' := by
    have hp : (resChar v.Comp).val = p := by rw [v.resChar_comp, hv]
    have := chosen_neBot hg
    obtain ⟨Z, hZ⟩ := (draw lc ma σ hx hs hg 0 rfl he hp).exists
    obtain ⟨E, ⟨D, hd, hsup⟩, h⟩ := (hZ.and (eventually_link hx.finitelyRamified
      hx.finitelyRamified hb.traceField.sameTrace hb)).exists
    have hval : End.HasEigenvalue ((X.wd v).coinv.ρ g) x :=
      (End.hasEigenvalue_iff_isRoot_charpoly ..).mpr (Polynomial.isRoot_of_mem_roots hx')
    obtain ⟨y, hy⟩ := hval.exists_hasEigenvector
    have hh := Launch.bound hs.dim_pos hd pipe h hsup hy.apply_eq_smul hy.2
    refine ⟨hh.1, ?_⟩
    have eq : (resCard Z.L : ℝ) = (v.q : ℝ) ^ deg g := by
      rw [Z.i.base.local_resCard_eq Z.iso.continuous, v.resCard_comp,
        ← Z.resDegree_eq, zpow_natCast, Nat.cast_pow]
    rw [zpow_mul, zpow_natCast, ← eq]
    exact hh.2
  ranks {F _ _ p p' _ _ X σ X' σ' _ _} hx hs he hx' hs' he' hb ht hd v hv g hg β n := by
    have hp : (resChar v.Comp).val = p := by rw [v.resChar_comp, hv]
    have := chosen_neBot hg
    obtain ⟨Z, hZ, hZ'⟩ :=
      ((draw lc ma σ hx hs hg (((X.wd v).coinv.ρ g - σ β • 1) ^ n) rfl he hp).and
        (draw lc ma σ' hx' hs' hg (((X'.wd v).coinv.ρ g - σ' β • 1) ^ n) hd.symm he' hp)).exists
    obtain ⟨E, hpulse, h, hβ⟩ :=
      ((hZ.and hZ').and ((eventually_link hx.finitelyRamified hx'.finitelyRamified ht hb).and
        (mem_eventually β))).exists
    obtain ⟨⟨D, hd, hsup⟩, D', hd', hsup'⟩ := hpulse
    exact Launch.ranks hs.dim_pos hd pipe h hd' hβ hsup hsup'

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
