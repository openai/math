module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.TOne
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TURSp
public import OAI.NumberTheory.Transcendence.Deep.PBC.Spec
public import Mathlib.RepresentationTheory.Basic

/-!
# Generic cohomology in degree one

For proper schemes over ℤ, eventually the modular curves.
Tate-twisted. At tower level `galOne` and with complex coefficients
`galOneC`. `localOne`: base change from qbar to local algebraic closure.

Also generic applications of proper base change `Fiber.bmap_bijective`.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
open Deep

namespace Deep.ATower.Hom
variable {p : ℕ} [Fact p.Prime] {A : ATower p} {B : ATower p} {C : ATower p}

lemma comp_smul (g : B.Hom C) (a : ℤ_[p]) (f : A.Hom B) :
    g.comp (a • f) = a • g.comp f := by
  ext
  exact adic_smul _ _ _

lemma smul_comp (a : ℤ_[p]) (g : B.Hom C) (f : A.Hom B) :
    (a • g).comp f = a • g.comp f := rfl

end Deep.ATower.Hom

lemma Et.pull_qiso_pbc [EtProperBaseChange.{0}]
    {X Y X' Y' : Scheme.{0}} {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y}
    [IsProper f] (sq : IsPullback j g f i) {y : Y} {y' : Y'}
    (hy : IsStrictCenter y) (hy' : IsStrictCenter y') (he : i y' = y)
    (n : ℕ) [NeZero n] :
    (Et.pull (ZMod n) j).Qiso := by
  have hc := EtProperBaseChange.compare sq hy hy' he
    (coeff_isGE (ZMod n) X).boundedBelow
    (CxSh.KilledBy.of_scalar.isTorsion (NeZero.pos n))
  exact hc.arrow (CxSh.Arrow.const (EtSite.map j) (.id _)) rfl
    (fun _ _ => Function.bijective_id)

namespace Modularity.LLC

open Arith Arith.Local
open scoped CScalar

variable (p : Nat.Primes) (X Y : Scheme.{0}) (q : Nat.Primes)

namespace Fiber

section

variable [EtProperBaseChange.{0}] {R S : Type} [CommRing R] [CommRing S]
  [StrictHenselian R] [StrictHenselian S] [IsProper (snd X R)]

lemma bmap_bijective (f : R →+* S) [IsLocalHom f] (n : ℕ) [NeZero n] (i : ℤ) :
    Function.Bijective (Et.pullH (ZMod n) (bmap X f) i) :=
  Et.pull_qiso_pbc (isPullback_bmap X f)
    (isStrictCenter_closedPoint _) (isStrictCenter_closedPoint _)
    (IsLocalRing.comap_closedPoint f) n i

lemma bmap_bijective_tower (f : R →+* S) [IsLocalHom f]
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ) (n : ℕ) :
    Function.Bijective ((Et.pullTower ℓ i (bmap X f)).f n) :=
  bmap_bijective X f (ℓ^n) i

end

abbrev galQ (g : GQ) : Fiber X qbar ⟶ Fiber X qbar :=
  bmap X g.toRingHom

@[simp] lemma galQ_one : galQ X 1 = 𝟙 _ := map_id

@[reassoc] lemma galQ_mul (g h : GQ) :
    galQ X (g*h) = galQ X g ≫ galQ X h :=
  bmap_comp X g.toRingHom h.toRingHom

@[reassoc] lemma xmap_galQ {X Y : Scheme.{0}} (f : X ⟶ Y) (g : GQ) :
    xmap qbar f ≫ galQ Y g = galQ X g ≫ xmap qbar f :=
  (xmap_bmap ..).trans (bmap_xmap ..).symm

lemma galQ_ofPt (g : GQ) (x : X.pt qbar) :
    galQ X g (ofPt x) = ofPt (x.map (g⁻¹).toRingHom) :=
  bmap_equiv_ofPt g.toRingEquiv _

@[reassoc] lemma gal_embed (g : GQp q) :
    gal X (Qpbar q) g ≫ bmap X (embed q) = bmap X (embed q) ≫ galQ X (loc q g) := by
  rw [gal, galQ, loc, ← bmap_comp, ← bmap_comp, comp_resQ]
  rfl

end Fiber

open _root_.OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber

abbrev etOne := Et.tower (Fiber X qbar) p 1

def galOne (g : GQ) : (etOne p X).Hom (etOne p X) :=
  (cycQ p g).val • Et.pullTower p 1 (galQ X g)

@[simp] lemma galOne_one :
    galOne p X 1 = .id _ := by simp [galOne]

lemma galOne_mul (g h : GQ) :
    galOne p X (g*h) = (galOne p X g).comp (galOne p X h) := by
  unfold galOne
  rw [map_mul, Units.val_mul, mul_smul, galQ_mul, Et.pullTower_comp, ATower.Hom.smul_comp,
    ATower.Hom.comp_smul]

lemma galOne_pull {X Y : Scheme.{0}} (f : X ⟶ Y) (g : GQ) :
    (galOne p X g).comp (Et.pullTower p 1 (xmap qbar f)) =
      (Et.pullTower p 1 (xmap qbar f)).comp (galOne p Y g) := by
  rw [galOne, galOne, ATower.Hom.comp_smul, ATower.Hom.smul_comp,
    ← Et.pullTower_comp, ← Et.pullTower_comp, xmap_galQ]

def galOneC : Representation ℂ GQ (etOne p X).CX where
  toFun g := (galOne p X g).cx
  map_one' := by rw [galOne_one, ATower.Hom.id_cx]; rfl
  map_mul' g h := by rw [galOne_mul, ATower.Hom.comp_cx]; rfl

lemma galOneC_def (g) : galOneC p X g = (galOne p X g).cx := rfl

lemma galOneC_pull {X Y : Scheme.{0}} (f : X ⟶ Y) (g : GQ) (x) :
    galOneC p X g ((Et.pullTower p 1 (xmap qbar f)).cx x) =
      (Et.pullTower p 1 (xmap qbar f)).cx (galOneC p Y g x) := by
  simpa only [ATower.Hom.comp_cx, galOneC_def, LinearMap.comp_apply]
    using congrArg (fun h => h.cx x) (galOne_pull p f g)

lemma galOneC_apply (g : GQ) (x) :
    galOneC p X g x =
      algebraMap ℤ_[p] ℂ (cycQ p g).val • (Et.pullTower p 1 (galQ X g)).cx x := by
  simp [galOneC_def, galOne]

abbrev localOne : (etOne p X).Hom (Et.tower (Fiber X (Qpbar q)) p 1) :=
  Et.pullTower p 1 (bmap X (embed q))

lemma localOne_pull {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (localOne p X q).comp (Et.pullTower p 1 (xmap qbar f)) =
      (Et.pullTower p 1 (xmap (Qpbar q) f)).comp (localOne p Y q) := by
  rw [localOne, localOne, ← Et.pullTower_comp, ← Et.pullTower_comp, xmap_bmap, bmap_xmap]

lemma localOne_gal (g : GQp q) :
    (localOne p X q).comp (galOne p X (loc q g)) =
      (cycQ p (loc q g)).val •
        (Et.pullTower p 1 (gal X (Qpbar q) g)).comp (localOne p X q) := by
  rw [localOne, galOne, ATower.Hom.comp_smul, ← Et.pullTower_comp, ← Et.pullTower_comp, gal_embed]

section
variable [EtProperBaseChange.{0}] [IsProper (snd X qbar)]

lemma localOne_bijective (n : ℕ) : Function.Bijective ((localOne p X q).f n) :=
  bmap_bijective_tower ..

def localOneC : (etOne p X).CX ≃ₗ[ℂ] (Et.tower (Fiber X (Qpbar q)) p 1).CX :=
  (localOne p X q).cxEquiv (localOne_bijective p X q)

lemma localOneC_apply (x) : localOneC p X q x = (localOne p X q).cx x := rfl

variable {X Y}

lemma localOneC_pull [IsProper (snd Y qbar)] (f : X ⟶ Y) (x) :
    localOneC p X q ((Et.pullTower p 1 (xmap qbar f)).cx x) =
      (Et.pullTower p 1 (xmap (Qpbar q) f)).cx (localOneC p Y q x) := by
  simpa only [ATower.Hom.comp_cx, localOneC_apply, LinearMap.comp_apply]
    using congrArg (fun h => h.cx x) (localOne_pull p q f)

variable (X)

lemma localOneC_gal (g : GQp q) (x) :
    localOneC p X q (galOneC p X (loc q g) x) =
      algebraMap ℤ_[p] ℂ (cycQ p (loc q g)).val •
        (Et.pullTower p 1 (gal X (Qpbar q) g)).cx (localOneC p X q x) := by
  simpa [galOneC_def, localOneC_apply] using congrArg (fun h => h.cx x) (localOne_gal p X q g)

end

end Modularity.LLC
end OAI.NumberTheory.Transcendence
