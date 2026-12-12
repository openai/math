module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XPeriods
public import OAI.NumberTheory.Transcendence.MixedTate.AV.UVE
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Geom
import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareMaps

/-!
# Vector extensions and de Rham cohomology

The pull to any vector extension restricts to an isomorphism on H¹,
also for 1-motives. The inverse pull combined with invariant forms
defines the `deRham` map. We prove the period formula and bijectivity
(for universal extensions of semiabelian varieties and of 1-motives).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Cell Geo Module

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  DiffSpace.derivedF DiffSpace.sectionsF DiffSpace.incF DiffSpace.leF
  DiffSpace.intoF DiffSpace.incΓF DiffSpace.leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  Deligne.extend Geo.dRforms SFT.extractD Cell.extractD

variable {k : Type} [Field k] (σ : k →+* ℂ)
local notation "s" => Sp.pt σ

namespace AGp

variable {G H : AGp (Sp k)}

lemma extendDual_injective (G : AGp (Sp k)) :
    Function.Injective (extendDual s (G := G)) := by
  intro ℓ m h
  refine LinearMap.ext fun v => (s).toRingHom.injective ?_
  rw [← extendDual_extend, ← extendDual_extend, h]

lemma BettiRule.deRham_bijective [Comparison] {L V : Type*} [AddCommGroup L]
    [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    {X : Cell (SchFT k)} {j : L →ₗ[ℤ] V} (r : BettiRule s X j)
    (f : Dual k G.ratLie →ₗ[k] X.HD 1) (log : L → G.Lie s)
    (hspan : Submodule.span ℂ (Set.range log) = ⊤)
    (hdim : finrank ℤ L = G.dim)
    (he : ∀ ℓ x, r.Z (X.period σ 1 (f ℓ)) x = extendDual s ℓ (log x)) :
    Function.Bijective f := by
  have := X.finite_HD σ 1
  have hr : finrank k (Dual k G.ratLie) = finrank k (X.HD 1) := by
    rw [← (X.isBC_period σ 1).finrank_eq, (X.isBaseChange_castB s 1 ℚ ℂ).finrank_eq,
      r.Q.finrank_eq]
    rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq, r.baseChange.finrank_eq, hdim]
    rfl
  rw [Function.Bijective, ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr,
    and_self]
  intro ℓ m h
  refine extendDual_injective σ G (LinearMap.ext_on_range hspan fun x => ?_)
  rw [← he, ← he, h]

namespace VecExt

variable [ExpTheory] [GeometryTheory] [Comparison]
include σ

lemma pullD_bijective (E : G.VecExt) (hg : G.Good) :
    Function.Bijective (pullD 1 (singleMap E.p.alg)) := by
  have := hg.connected s
  have := (E.good hg).connected s
  rw [pullD_bijective_iff σ]
  exact BettiRule.Comm.bijective (bettiRule_comm E.p) (E.liftZ s).symm.bijective

variable [CharZero k]

lemma pullD_deRham (E : G.VecExt) (hg : G.Good) (ℓ) :
    pullD 1 (singleMap E.p.alg) (E.deRham ℓ) = E.total.invariantD ℓ :=
  pullD_unpullD (E.pullD_bijective σ hg) _

lemma deRham_comp (E : G.VecExt) (hg : G.Good) (ℓ : Dual k G.ratLie) :
    E.deRham (ℓ.comp (E.p.d _)) = G.invariantD ℓ :=
  (E.pullD_bijective σ hg).1 (by rw [pullD_deRham σ _ hg, pullD_invariantD])

lemma deRham_naturality (hg : G.Good) (hh : H.Good) (f : G ⟶ H)
    {E : G.VecExt} {P : H.VecExt} (φ : E.total ⟶ P.total)
    (w : φ ≫ P.p = E.p ≫ f) (ℓ : Dual k P.total.ratLie) :
    pullD 1 (singleMap f.alg) (P.deRham ℓ) = E.deRham (ℓ.comp (φ.d _)) := by
  apply (E.pullD_bijective σ hg).1
  rw [E.pullD_deRham σ hg, ← LinearMap.comp_apply, ← pullD_comp, ← singleMap_comp,
    ← comp_alg, ← w, comp_alg, singleMap_comp, pullD_comp, LinearMap.comp_apply,
    P.pullD_deRham σ hh, pullD_invariantD]

section
variable [PreconnectedSpace (G.pt (Sp.pt σ))]

lemma Z_period_deRham (E : G.VecExt) (hg : G.Good) (ℓ) (v : G.lattice s) :
    (G.bettiRule s).Z ((single G.alg).period σ 1 (E.deRham ℓ)) v =
    extendDual s ℓ (E.liftZ s v) := by
  have := (E.good hg).connected s
  have := (E.good hg).smooth
  rw [← Z_period_invariantD, ← E.pullD_deRham σ hg, period_pullD,
    bettiRule_comm E.p, dZ_liftZ]

lemma Q_period_deRham (E : G.VecExt) (hg : G.Good) (ℓ) (v : G.latticeQ s) :
    (G.bettiRule s).Q ((single G.alg).period σ 1 (E.deRham ℓ)) v =
    extendDual s ℓ (E.liftQ s v) := by
  have := (E.good hg).connected s
  have := (E.good hg).smooth
  rw [← Q_period_invariantD, ← E.pullD_deRham σ hg, period_pullD,
    BettiRule.Comm.Q (bettiRule_comm E.p) (E.p.dQ s) (fun _ => rfl), dQ_liftQ]

end

lemma Universal.deRham_bijective [UVETheory] {E : G.VecExt} (h : E.Universal) (hg : G.Semi) :
    Function.Bijective E.deRham := by
  have := hg.good.connected s
  refine BettiRule.deRham_bijective σ (G.bettiRule s) _ (Subtype.val ∘ E.liftZ s)
    ?_ (h.finrank_lattice hg s) (E.Z_period_deRham σ hg.good)
  rw [(E.liftZ s).surjective.range_comp, Subtype.range_val]
  exact (h.balanced hg s).span

end VecExt
end AGp

namespace OneMotive

open AGp

variable [ExpTheory] [GeometryTheory]

def bettiRule (M : OneMotive k) (t : (Sp k).pt ℂ) :
    BettiRule t M.cell (TensorProduct.mk ℤ ℚ (M.Lat t) 1) :=
  have := M.semi.good.connected t
  M.labels.bettiRule M.u t

namespace VecExt

variable {M : OneMotive k}

def bettiRule (E : M.VecExt) (t : (Sp k).pt ℂ) :
    BettiRule t E.cell (TensorProduct.mk ℤ ℚ (E.total.Lambda E.u t) 1) :=
  have := E.good.connected t
  M.labels.bettiRule E.u t

lemma comm_cellMap (E : M.VecExt) (t : (Sp k).pt ℂ) :
    (E.bettiRule t).Comm (M.bettiRule t) E.cellMap (E.projLat t) := by
  have := M.semi.good.connected t
  have := E.good.connected t
  intro R _ c x
  exact M.labels.comm_markCellMap E.u t M.u E.p E.markers_p
    (E.projLat t) (fun _ => rfl) (fun _ => rfl) c x

variable [Comparison]
include σ

lemma pullD_bijective (E : M.VecExt) :
    Function.Bijective (pullD 1 E.cellMap) := by
  rw [pullD_bijective_iff σ]
  exact BettiRule.Comm.bijective (E.comm_cellMap s) (E.liftLat s).symm.bijective

variable [CharZero k]

lemma pullD_deRham (E : M.VecExt) (ℓ) :
    pullD 1 E.cellMap (E.deRham ℓ) = E.total.invariantRelD (SFT.markMap E.markers) ℓ :=
  pullD_unpullD (E.pullD_bijective σ) _

lemma deRham_comp (E : M.VecExt) (ℓ : Dual k M.G.ratLie) :
    E.deRham (ℓ.comp (E.p.d _)) = M.G.invariantRelD (SFT.markMap M.markers) ℓ := by
  apply (E.pullD_bijective σ).1
  rw [pullD_deRham σ]
  exact (pullD_invariantRelD E.p _ _ _ (SFT.markMap_square _ id E.markers_p) ℓ).symm

lemma Z_period_deRham (E : M.VecExt) (ℓ) (x : M.Lat s) :
    (M.bettiRule s).Z (M.cell.period σ 1 (E.deRham ℓ)) x =
    extendDual s ℓ (E.lift s x) := by
  have := E.good.connected s
  have := E.good.smooth
  conv_lhs =>
    rw [← E.projLat_liftLat x, ← E.comm_cellMap, ← period_pullD, E.pullD_deRham σ]
  exact Labels.Z_period_invariantRelD σ M.labels E.u ℓ (E.liftLat s x)

lemma Universal.deRham_bijective [UVETheory] {E : M.VecExt} (h : E.Universal) :
    Function.Bijective E.deRham :=
  BettiRule.deRham_bijective σ (M.bettiRule s) _ (E.lift s)
    (h.balanced s).span ((M.finrank_lat s).trans (h.dim s).symm) (E.Z_period_deRham σ)

end VecExt
end OneMotive

end OAI.NumberTheory.Transcendence
