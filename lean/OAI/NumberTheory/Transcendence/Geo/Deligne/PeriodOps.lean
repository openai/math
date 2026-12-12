module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Comparison
public import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps
public import OAI.NumberTheory.Transcendence.LinearAlgebra.BCCancel

/-!
# Periods: comparison and compatibilities

All under `Geo.Comparison`. See `Period` for definition.
`holBet` maps Betti to extended holomorphic Rham cohomology.
`period` is determined by `via_period`:
realization agrees with the holomorphic image of the period.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Function

attribute [local implicit_reducible] SFT.baseChangeFunctor

namespace OAI.NumberTheory.Transcendence

open Analytic

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
  Geo.compareMap Geo.toHol Geo.Nunit Geo.holVia
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  Cell.coh Cell.cohNat Cx.Hom.H Cell.betSh
attribute [local instance] Cx.ScalarF.comp'

namespace Geo

class Comparison : Prop extends DRComparison, ZigComparison, Cell.HBFinite

theorem Comparison.assemblyStep [DRComparison] [ZigComparison] [Cell.HBFinite] :
    Comparison := { }

end Geo

namespace Cell
open Geo

variable {K L : Type} [Field K] [Field L]
    (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ)

/-- Betti to holomorphic on cohomology. -/
def holBet : X.HB (Sp.pt s) ℂ i →ₗ[ℂ] (X.coh (holExt s)).H i :=
  (X.cohNat (holVia s)).HLinear (cohNat_linear (holVia_linear s)) i ∘ₗ
    { X.betSh (SFT.anFunctor (Sp.pt s)) ℂ i with map_smul' := X.betSh_smul _ _ i }

lemma holBet_apply (x) :
    X.holBet s i x = (X.cohNat (holVia s)).H i
      (X.betSh (SFT.anFunctor (Sp.pt s)) ℂ i x) :=
  rfl

variable [Comparison]

lemma holBet_bijective : Bijective (X.holBet s i) :=
  (X.qiso_cohNat_holVia s i).comp
    (ZigComparison.zigs X (Sp.pt s) ℂ i).bijective_betSh

lemma holBet_eq {x : X.HB (Sp.pt s) ℂ i} {z} (h : Zig x z) :
    X.holBet s i x = (X.cohNat (holVia s)).H i z := by
  rw [holBet_apply, ((ZigComparison.zigs X _ ℂ i).betSh_eq x z).mpr h]

lemma periodRel_iff (x y) :
    X.PeriodRel s i x y ↔
      (X.cohNat (holRealize s)).H i x = X.holBet s i y := by
  constructor
  · rintro ⟨_, hx, hy⟩
    rw [hx, X.holBet_eq s i hy]
  · exact fun h => ⟨_, h, (ZigComparison.zigs X _ ℂ i).zig_betSh y⟩

lemma period_eq_iff (x y) :
    X.period s i x = y ↔ X.PeriodRel s i x y := by
  let φ := (X.cohNat (holRealize s)).HSemilinear
    (X.hbc_cohNat_holRealize s).semi i
  let e := LinearEquiv.ofBijective _ (X.holBet_bijective s i)
  have h : ∀ a b, e.symm.toLinearMap.comp φ a = b ↔ X.PeriodRel s i a b := by
    intro a b
    rw [periodRel_iff]
    exact e.symm_apply_eq
  rw [X.period_eq_of_rel s i _ h]
  exact h x y

lemma period_rel (x) : X.PeriodRel s i x (X.period s i x) :=
  (X.period_eq_iff s i ..).mp rfl

lemma via_period (x) :
    X.holBet s i (X.period s i x) = (X.cohNat (holRealize s)).H i x :=
  ((X.periodRel_iff s i ..).mp (X.period_rel ..)).symm

lemma isBC_period : IsBC s (X.period s i) := by
  refine ((IsBC.iff_bijective_id _).mpr (X.holBet_bijective s i)).cancel_left _ ?_
  exact ((X.hbc_cohNat_holRealize s).isBC i).congr rfl (fun x => (X.via_period s i x).symm)

lemma injective_period : Injective (X.period s i) :=
  (X.isBC_period s i).field_injective

lemma span_period : Submodule.span ℂ (Set.range (X.period s i)) = ⊤ :=
  (X.isBC_period s i).span_range

lemma finite_HD (_s : K →+* ℂ) (i : ℤ) : Module.Finite K (X.HD i) :=
  (X.isBC_period _s i).finite_iff.mpr (HBFinite.finite ..)

lemma period_eq_iff_via (x y) :
    X.period s i x = y ↔
      (X.cohNat (holRealize s)).H i x = X.holBet s i y :=
  (X.period_eq_iff s i x y).trans (X.periodRel_iff ..)

lemma period_eq_iff_of_zig (x) {y : X.HB (Sp.pt s) ℂ i} {z} (h : Zig y z) :
    X.period s i x = y ↔
      (X.cohNat (holRealize s)).H i x = (X.cohNat (holVia s)).H i z := by
  rw [period_eq_iff_via, X.holBet_eq s i h]

variable {X} {Y : Cell (SchFT K)}

lemma holBet_pullB (f : X ⟶ Y) (y) :
    X.holBet s i (pullB (Sp.pt s) ℂ i f y) =
      (pull (holExt s) f).H i (Y.holBet s i y) := by
  refine (X.holBet_eq s i (((ZigComparison.zigs Y _ ℂ i).zig_betSh y).pull f)).trans ?_
  exact (Cx.square_H_apply (cohNat_naturality (holVia s) f) _).symm

lemma period_pullD (f : X ⟶ Y) (y) :
    X.period s i (pullD i f y) = pullB (Sp.pt s) ℂ i f (Y.period s i y) := by
  rw [period_eq_iff_via, holBet_pullB, via_period]
  exact (Cx.square_H_apply (cohNat_naturality (holRealize s) f) _).symm

section AlongOps
variable {s} {t : L →+* ℂ} {σ : K →+* L} (h : t.comp σ = s)
  {Z : Cell (SchFT L)}

lemma Along.holBet_pullB (f : Along Z X (Sp.map σ)) (x) :
    Z.holBet t i (f.pullB ℂ i (hol_pt_comp h) x) =
      (f.pull (holExtBase s t σ h)).H i (X.holBet s i x) := by
  refine (Z.holBet_eq t i (((ZigComparison.zigs X _ ℂ i).zig_betSh x).along
    f (SFT.anBC _ (hol_pt_comp h)))).trans ?_
  let a : Cx.NatX (anGod s ℂ) ((SFT.baseChangeFunctor (Sp.map σ)).op ⋙ anGod t ℂ) :=
    .ofNatTrans (Functor.whiskerRight (NatTrans.op (SFT.anBC _ (hol_pt_comp h)))
      (Betti.sheafTheory ℂ))
  exact Cx.square_H_apply (f.pull_square a (holExtBase s t σ h)
    (holVia s) (holVia t) (fun A => (holVia_base s t σ h A).symm)) _

lemma Along.period_pullD (f : Along Z X (Sp.map σ)) (x) :
    Z.period t i (f.pullD i x) = f.pullB ℂ i (hol_pt_comp h) (X.period s i x) := by
  rw [period_eq_iff_via, Along.holBet_pullB, via_period]
  exact Cx.square_H_apply (f.pull_square (dRbase σ) (holExtBase s t σ h)
    (holRealize s) (holRealize t) (fun A =>
      congrArg (fun a => Cx.NatX.app a (op A)) (holRealize_base s t σ h).symm)) x

end AlongOps

section Shift
variable (X) {i j d : ℤ}

lemma holBet_shiftB (h : d+j=i) (x) :
    X.holBet s j (X.shiftB (Sp.pt s) ℂ h x) =
      X.HShift (holExt s) h ((X.shift d).holBet s i x) := by
  refine (X.holBet_eq s j ((zig_shift_iff _ _ h _ _).mp
    ((ZigComparison.zigs (X.shift d) _ ℂ i).zig_betSh x))).trans ?_
  exact (HShift_nat _ h (holVia s) _).symm

lemma period_shiftD (h : d+j=i) (x) :
    X.period s j (X.shiftD h x) =
      X.shiftB (Sp.pt s) ℂ h ((X.shift d).period s i x) := by
  rw [period_eq_iff_via, holBet_shiftB, via_period]
  exact (HShift_nat _ h (holRealize s) _).symm

lemma period_shiftD_symm (h : d+j=i) (x) :
    (X.shift d).period s i ((X.shiftD h).symm x) =
      (X.shiftB (Sp.pt s) ℂ h).symm (X.period s j x) := by
  rw [LinearEquiv.eq_symm_apply, ← period_shiftD, LinearEquiv.apply_symm_apply]

end Shift

lemma holBet_δB (f : X ⟶ Y) {i j : ℤ} (h : i+1=j) (x) :
    (cone f).holBet s j (δB (Sp.pt s) ℂ f h x) =
      coneδ (holExt s) f h (X.holBet s i x) := by
  refine ((cone f).holBet_eq s j (((ZigComparison.zigs X _ ℂ i).zig_betSh x).delta f h)).trans ?_
  exact (DFunLike.congr_fun ((coneLES_nat _ f (holVia s)).comm_δ h) _).symm

lemma period_δD (f : X ⟶ Y) {i j : ℤ} (h : i+1=j) (x) :
    (cone f).period s j (δD f h x) =
      δB (Sp.pt s) ℂ f h (X.period s i x) := by
  rw [period_eq_iff_via, holBet_δB, via_period]
  exact (DFunLike.congr_fun ((coneLES_nat _ f (holRealize s)).comm_δ h) _).symm

section FromN
variable (X)

omit [Comparison] in
lemma holVia_eq (z) :
    (X.cohNat (holVia s)).H i z =
      (X.cohNat (holUnit s)).H i ((X.cohNat (toHol s)).H i z) := by
  unfold holVia
  rw [cohNat_comp, Cx.Hom.comp_H]; rfl

lemma via_period_fromN (x) :
    X.holBet s i (X.period s i (X.fromN i x)) =
      (X.cohNat (holUnit s)).H i ((X.cohNat (NtoHol s)).H i x) := by
  rw [via_period]
  exact X.cohNat_H_square (holRealize_unit s) i x

lemma period_fromN (x) {y : X.HB (Sp.pt s) ℂ i} {z} (h : Zig y z)
    (e : (X.cohNat (NtoHol s)).H i x = (X.cohNat (toHol s)).H i z) :
    X.period s i (X.fromN i x) = y := by
  apply (X.holBet_bijective s i).injective
  rw [via_period_fromN, X.holBet_eq s i h, holVia_eq, e]

lemma period_fromN_eq_iff (hs : ∀ a, Smooth (X.X a).π) (x)
    {y : X.HB (Sp.pt s) ℂ i} {z} (h : Zig y z) :
    X.period s i (X.fromN i x) = y ↔
      (X.cohNat (NtoHol s)).H i x = (X.cohNat (toHol s)).H i z := by
  rw [← (X.holBet_bijective s i).injective.eq_iff, via_period_fromN,
    X.holBet_eq s i h, holVia_eq, (X.qiso_cohNat_holUnit s hs i).injective.eq_iff]

end FromN

section Single

variable (A : SchFT K)

omit [Comparison] in
private lemma move_eq {H H' : Type*} {e : H → H'} (he : Injective e)
    {x y : H} {x' y' : H'} (hx : e x = x') (hy : e y = y') :
    x = y ↔ x' = y' := by
  rw [← hx, ← hy, he.eq_iff]

lemma single_period_eq_iff (x)
    {y : (single A).HB (Sp.pt s) ℂ i} {z}
    (h : Betti.ClassZig (singleB (Sp.pt s) ℂ i A y) z) :
    (single A).period s i x = y ↔
      ((holRealize s).app (op A)).H i (singleD i A x) = ((holVia s).app (op A)).H i z := by
  obtain ⟨z, rfl⟩ := (Cx.isoH (cohSingleIso (anGod s ℂ) A) i).surjective z
  rw [(single A).period_eq_iff_of_zig s i x ((zig_single_iff A y z).mpr h)]
  exact move_eq (Cx.isoH (cohSingleIso (holExt s) A) i).injective
    (Cx.square_H_apply (cohSingleIso_nat _ (holRealize s) A) x)
    (Cx.square_H_apply (cohSingleIso_nat _ (holVia s) A) z)

lemma single_period_fromN_eq_iff [Smooth A.π] (x)
    {y : (single A).HB (Sp.pt s) ℂ i} {z}
    (h : Betti.ClassZig (singleB (Sp.pt s) ℂ i A y) z) :
    (single A).period s i ((single A).fromN i x) = y ↔
      ((NtoHol s).app (op A)).H i ((cohSingleIso (N K) A).hom.H i x) =
        ((toHol s).app (op A)).H i z := by
  obtain ⟨z, rfl⟩ := (Cx.isoH (cohSingleIso (anGod s ℂ) A) i).surjective z
  rw [(single A).period_fromN_eq_iff s i (fun _ => ‹Smooth A.π›) x
    ((zig_single_iff A y z).mpr h)]
  exact move_eq (Cx.isoH (cohSingleIso (Hol s) A) i).injective
    (Cx.square_H_apply (cohSingleIso_nat _ (NtoHol s) A) x)
    (Cx.square_H_apply (cohSingleIso_nat _ (toHol s) A) z)

lemma period_constD (a : K) :
    singleB (Sp.pt s) ℂ 0 A ((single A).period s 0 (constD A a)) =
      Betti.constClass _ (s a) := by
  rw [← LinearEquiv.eq_symm_apply, single_period_eq_iff s 0 A _ (by
    rw [LinearEquiv.apply_symm_apply]
    exact Betti.classZig_const _)]
  rw [singleD_constD, Cx.square_H_apply (holRealize_const s A)]

  rewrite [Cx.Hom.comp_H, AddMonoidHom.comp_apply, Cx.single.HEquiv_symm_apply,
    Cx.Hom.H_cl _ (Cx.single.cycle _)]
  rfl

end Single

lemma period_unitD (a : K) :
    (single (SFT.base (Sp K))).period s 0 (unitD K a) = unitB (Sp.pt s) ℂ (s a) := by
  apply (singleB _ ℂ 0 _).injective
  rw [singleB_unitB]; exact period_constD ..

include s in
lemma bijective_unitD : Bijective (unitD K) := by
  let h : IsBC s (IsBC.ringHom s).linearMap := IsBC.ringHom s
  exact (h.map_bijective_iff (isBC_period _ s 0)
    (b := (unitB (Sp.pt s) ℂ).toLinearMap) (fun a => (period_unitD s a).symm)).mp
    (unitB (Sp.pt s) ℂ).bijective

end Cell
end OAI.NumberTheory.Transcendence
