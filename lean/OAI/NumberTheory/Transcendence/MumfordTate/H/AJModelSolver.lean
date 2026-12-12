module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJLaws
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSolverDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysFacts
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed

import OAI.NumberTheory.Transcendence.MumfordTate.Realization.AdicTrans
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchPure
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Etale
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBase
import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure

/-!
# Solver for geometric cohomology from solver for systems

The last geometric link of our proof of thm:H-AJ. The model attached
to a scheme, codimension and embedding is realized by a geometric
system (in integral coordinates); of pure weight −1 in the
smooth projective case.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
noncomputable section

open AlgebraicGeometry Matrix Groups Deep Arith.Local Cell
open scoped TensorProduct

variable {k : Type} [Field k] [NumberField k] {X : SchFT k}
  {a : ℕ} {s : k →+* ℂ} {n : Type} [DecidableEq n] [Fintype n]

section

variable (pp : PP)
local notation "Y" => Cell.single X
local notation "i" => degree a
local notation "K" => fieldOf s
local notation "M" => model X a s

private abbrev tate (L : IntermediateField ℚ ℂ) : Sys L Unit :=
  tateSys.base bot_le

private lemma ta (L : IntermediateField ℚ ℂ) : (tate L).TateAction RI.hod :=
  tateSys_tateAction

private abbrev twist (r : (Y).Frames s i n) : Sys K n :=
  (r.sys pp K).tateTwist (tate K) a

variable [RealizationKit] (r : (Cell.single X).Frames s (degree a) n)

omit [NumberField k] [DecidableEq n] in
private lemma arch_int (hz : (Y).IntegralBasis (Sp.pt s) i r.b)
    (R : Type) [Field R] [CharZero R] (x : (Y).HB (Sp.pt s) ℤ i) (j) :
    ((Y).castBasis _ i ℚ R r.b).equivFun ((Y).castB _ i ℤ R x) j = hz.coords x j := by
  rw [Module.Basis.equivFun_apply, ← (Y).castB_castB _ i ℤ ℚ R, castBasis_repr,
    ← hz.coords_apply, ← IsScalarTower.algebraMap_apply]
  simp

attribute [local implicit_reducible] model Arch Et geometricEt

variable (p : Nat.Primes)

private def lamEt : ((M).et p).Q ≃ₗ[ℚ_[p]] ((Y).HB (Sp.pt s) ℚ_[p] i) :=
  ((Y).geomBETIso (landsQ s) p i).symm

private lemma lamEt_int (x : (Y).HB (Sp.pt s) ℤ i) :
    lamEt p ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (M).toEt p x) = (Y).castB _ i ℤ ℚ_[p] x := by
  apply ((Y).geomBETIso (landsQ s) p i).injective
  rw [lamEt, LinearEquiv.apply_symm_apply,
    ← (Y).castB_castB _ i ℤ ℤ_[p] ℚ_[p], geomBETIso_toRat, geomBETIsoZ_castB]
  rfl

private abbrev twistFactor (p : Nat.Primes) (a : ℕ) (σ : GQ) : ℚ_[p] :=
  ((cycQ p σ).val : ℚ_[p]) ^ a

omit [RealizationKit] in
private lemma act_eq (σ : Γ s) (x) :
    ((M).et p).ρQ σ x =
      twistFactor p a σ • ((Y).geomAlong σ.val (Over.of σ)).pullET p i x := by
  change ((etTransport Y a p i (Over.of σ)).baseChange ℚ_[p]) x =
    twistFactor p a σ • (((Y).geomETZconj σ.val (Over.of σ) p i).baseChange ℚ_[p]) x
  rw [etTransport, LinearMap.baseChange_smul, LinearMap.smul_apply,
    ← IsScalarTower.algebraMap_smul (R := ℤ_[p]) ℚ_[p], map_pow]
  rfl

private lemma lamEt_act (σ : Γ s) (x) :
    lamEt p (((M).et p).ρQ σ x) =
      twistFactor p a σ • (Y).qpTrans s s σ p i (lamEt p x) := by
  apply ((Y).geomBETIso (landsQ s) p i).injective
  rw [lamEt, LinearEquiv.apply_symm_apply, map_smul,
    geomBETIso_qpTrans (hs := landsQ s) (h := Over.of σ),
    LinearEquiv.apply_symm_apply]
  exact act_eq ..

variable [SysFacts pp]

private lemma geo_tate (L : IntermediateField ℚ ℂ) : GeometricAt pp L (tate L) :=
  GeometricAt.base (geometric_tateSys pp) bot_le

private lemma geo_sys : Geometric pp K (r.sys pp K) :=
  r.sys_geometric pp (le_algebraicClosure ℚ ℂ K) (lands s)

private lemma geo_twist : Geometric pp K (twist pp r) :=
  (sysRule pp K).closed.tateTwist (geo_sys pp r) (geo_tate pp K) a

private lemma rho_twist (σ : Γ s) :
    ((twist pp r).rhoAdic p σ).val =
      twistFactor p a σ • LinearMap.toMatrix
        ((Y).castBasis _ i ℚ ℚ_[p] r.b)
        ((Y).castBasis _ i ℚ ℚ_[p] r.b)
        ((Y).qpTrans s s σ p i) := by
  rw [twist, (geo_sys pp r).etale.tateTwist_rhoAdic (geo_tate pp K).etale,
    tate, RSys.base_rhoAdic, tateSys_rhoAdic, Frames.sys_rhoAdic,
    gl_smul_val, Units.val_zpow_eq_zpow_val, zpow_natCast,
    (Y).etTrans_eq_toMatrix (landsQ s) (landsQ s) (Over.of σ)]
  rfl

private def coords (hz : (Y).IntegralBasis (Sp.pt s) i r.b) : Coords M (twist pp r) where
  z := hz.coords
  surj := hz.coords_surjective
  arch := r.bcBasis.equivFun
  arch_j := arch_int r hz ℂ
  et p := (lamEt p).trans ((Y).castBasis _ i ℚ ℚ_[p] r.b).equivFun
  et_j p x j := by
    rw [LinearEquiv.trans_apply, lamEt_int]
    exact arch_int r hz ℚ_[p] x j
  span p := ((Y).isBaseChange_geomBETZ (landsQ s) p i).isBC.span_range
  arch_F x := by
    rw [twist, (ta K).tateTwist_F, zero_add, Frames.sys_F, Frames.mem_F,
      Frames.B_eq, LinearEquiv.symm_apply_apply]
    rfl
  et_act p σ x := by
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, lamEt_act, map_smul,
      rho_twist, smul_mulVec]
    congr 1
    symm
    exact LinearMap.toMatrix_mulVec_repr ..

omit [SysFacts pp] in
private lemma pure_twist [Smooth X.π] [IsProjective X.π] [Geo.Mixed] :
    (twist pp r).PureWeight RI.hod (-1) := by
  have h : (r.sys pp K).PureWeight RI.hod i := r.arch_pureWeight K
  rw [show -1 = degree a - 2 * a by unfold degree; omega]
  exact h.tateTwist (ta K) a

end

variable [RealizationKit] (pp : PP) [SysFacts pp]

omit [NumberField k] in
private lemma exists_integral (X : SchFT k) (a : ℕ) (s : k →+* ℂ) :
    ∃ (n : FI) (r : (single X).Frames s (degree a) n),
      (single X).IntegralBasis _ _ r.b := by
  obtain ⟨n,b,hb⟩ := (single X).exists_integralBasis (Sp.pt s) (degree a)
  exact ⟨FI.of (Fin n), Frames.ofB b, hb⟩

public theorem model_realized :
    Realized (Geometric pp (fieldOf s)) (model X a s) := by
  obtain ⟨n,r,h⟩ := exists_integral X a s
  exact ⟨n, _, geo_twist pp r, ⟨coords pp r h⟩⟩

public theorem model_realizedPure [Geo.Mixed] [Smooth X.π] [IsProjective X.π] :
    RealizedPure (Geometric pp (fieldOf s)) (model X a s) := by
  obtain ⟨n,r,h⟩ := exists_integral X a s
  exact ⟨n, _, geo_twist pp r, ⟨coords pp r h⟩, pure_twist pp r⟩

public theorem Laws.of_soluble [Geo.Mixed] (h : SolubleAll (Geometric pp)) : Laws where
  good X a s p := (h (fieldOf s)).good _ (model_realized pp (X := X) (a := a)) p
  solver X _ _ a s := ((h _).solver _ (model_realizedPure pp)).mono (by
    rintro _ ⟨X',rfl⟩; exact model_realized pp)
  pullF f _ hy := pullB_mem_F f hy

end
end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
