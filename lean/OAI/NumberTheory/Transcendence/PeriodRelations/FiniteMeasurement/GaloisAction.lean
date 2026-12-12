module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Transport
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.PeriodComparison
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtFibers

/-!
# Field paths: gauge compatibility and arithmetic action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

open Premeasurement Curves Betti Groups Cell Site Matrix
open AlgebraicGeometry CategoryTheory
open scoped Polynomial

variable {k : Type} [Field k] {n r : ℕ} {S : Scene n r k} {P : Shape}
variable (x y : Port S P)
variable {a : k} (hx : x.At a) (hy : y.At a)

namespace Port

lemma anchored (hx : x.At a) :
    (Sp.map (Polynomial.evalRingHom a)).pt (Sp.pt x.s) =
      probe x.s (S.plane x.s) x.z :=
  (point_eval x.s a).trans (congrArg (point x.s) hx)

lemma cradle_base (hx : x.At a) :
    Sp.map x.s ≫ Sp.map (Polynomial.evalRingHom a) = x.geo.hom ≫ gate S :=
  congrArg Scheme.pt.hom ((x.anchored hx).trans (gate_pt ..).symm)

/-- From complex cell to fiber over anchor. -/
def cradle (hx : x.At a) : Along x.X (S.fiber a) (Sp.map x.s) :=
  (S.cell.isCart_bc _).lift (x.leg.arrow.comp' (back S) _ rfl) _ (x.cradle_base hx)

variable (p : Nat.Primes) [ArtinKit]

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx Along.pullHet
attribute [local irreducible] Along.etLift

lemma et_cradle (i) :
    (x.cradle hx).etLift p r (target x.s) (x.seat.atBasis a hx i) = x.ebasis p i := by
  rw [ebasis_apply, legBasis_apply]
  erw [Seat.atBasis_apply, Scene.atFiber_apply,
    ← Along.etLift_comp' _ _ (x.cradle_base hx) p r (target x.s) (x.anchored hx),
    cradle, Along.IsCart.lift_comp',
    Along.etLift_comp' _ _ rfl p r (pt_idC (pano S x.s x.z)) (gate_pt ..),
    Along.etLift_apply]
  rfl

variable [CharZero k] [SmoothGeneric] [StiffGeometry] [EtCellPBC.{0}]

open MumfordTate

set_option backward.isDefEq.respectTransparency false in
lemma sweep_field (σ : GalC) (hσ : ∀ b, σ (x.s b) = y.s b) :
    GeneralLinearGroup.map (ZHat.localMap p)
        ((sweep S P).ρ x y (fieldEmb x y hx hy σ hσ).path) =
      relay p hσ (x.seat.atBasis a hx) (y.seat.atBasis a hy) := by
  let e := fieldEmb x y hx hy σ hσ
  let z : Along y.X x.X (Sp.map σ.toRingHom) :=
    x.leg.cart.lift y.leg.arrow _ e.comm
  have lift : z.base ≫ x.leg.arrow.base = y.leg.arrow.base := Along.IsCart.lift_base ..
  have sq : Sp.map σ.toRingHom ≫ Sp.map x.s = Sp.map y.s := by
    rw [← Sp.map_comp]
    exact congrArg Sp.map (DFunLike.ext _ _ hσ)
  have comm : z.comp' (x.cradle hx) _ sq = y.cradle hy := by
    apply (S.cell.isCart_bc (Sp.map (Polynomial.evalRingHom a))).hom_ext
    simp [cradle, ← lift]
  let u := (x.pal.adic p).trET x.leg y.leg e.path
  have go (i) :
      (y.cradle hy).etLift p r (source hσ) (x.seat.atBasis a hx i) =
        u (x.ebasis p i) := by
    have w : (Sp.map σ.toRingHom).pt (Sp.pt σ.symm.toRingHom) =
        Sp.pt (RingHom.id ℂ) := by
      rw [Sp.map_pt, Sp.toRingHom_pt]
      exact congrArg Sp.pt (DFunLike.ext _ _ σ.symm_apply_apply)
    rw [← comm, ← x.et_cradle hx]
    exact ((x.pal.adic p).trET_embedding x.leg y.leg e z lift _).trans
      (Along.pullET_etLift z (x.cradle hx) sq p r w (target x.s) _)
      |>.symm
  have h := expresses p hσ (y.cradle hy) (x.seat.atBasis a hx) (y.seat.atBasis a hy)
  simp_rw [go, et_cradle] at h
  apply Units.ext
  refine Eq.trans (map_combined x.pal y.pal e.path p) ?_
  exact (Expresses.toMatrix (x.ebasis p) (y.ebasis p) u.toLinearMap).unique h
    (y.ebasis p).linearIndependent

lemma sweep_arith (hs : LandsIn x.s qbar) (σ : GalC) (hσ : ∀ b, σ (x.s b) = x.s b) :
    GeneralLinearGroup.map (ZHat.localMap p)
        ((sweep S P).ρ x x (fieldEmb x x hx hx σ hσ).path) =
      (S.fiber a).etTrans p (galCRes σ) (x.seat.atBasis a hx) (x.seat.atBasis a hx) :=
  (x.sweep_field ..).trans (relay_eq_etTrans p hs hs hσ ..)

lemma sweep_twined [Geo.Comparison] [EmptyNatural] (σ : GalC) (hσ : ∀ b, σ (x.s b) = y.s b) :
    x.Twined y hx hy σ (GeneralLinearGroup.map (wireEmb p)
      ((sweep S P).ρ x y (fieldEmb x y hx hy σ hσ).path)) := by
  refine ⟨relayGauge p x.s σ, fun d => ?_⟩
  exact (congrArg (GeneralLinearGroup.map (Arith.Local.stdEmb p))
    (x.sweep_field y hx hy p σ hσ)).trans
      (signal_gauge p hσ (x.frames hx d) (y.frames hy d) rfl)

end Port
end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
