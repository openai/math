module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Betti
public import OAI.NumberTheory.Transcendence.Geo.PD.Line
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJGeomBETZ
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJGeomEtView
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Kummer
public import OAI.NumberTheory.Transcendence.Deep.Et.CupMore
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Shared.ModCyc
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmHB
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Arch


@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Transcendence

/-! ## Trivializing the Tate twist -/

namespace KummerRoot

variable {m n : ℕ}

/-- Identity section in standard Tate coordinates (`exp(2πi/n)`). -/
def tateZeta (n : ℕ) [NeZero n] : KummerRoot n qbar :=
  ofField (isPrimitiveRoot_tateRoot n) (NeZero.ne _)

lemma ζ_tateZeta (n : ℕ) [NeZero n] : (tateZeta n).ζ = tateRoot n := rfl

lemma lower_tateZeta [NeZero m] [NeZero n] (h : m ∣ n) :
    (tateZeta n).lower h = tateZeta m := KummerRoot.ext <| tateRoot_pow_div h

open Arith.Local

lemma map_tateZeta (p : ℕ) [Fact p.Prime] (n : ℕ) (σ : GQ) :
    (tateZeta (p^n)).map σ.toAlgHom.toRingHom =
      (tateZeta (p^n)).twist
        (Units.map (PadicInt.toZModPow n).toMonoidHom (cycQ p σ)) :=
  KummerRoot.ext <| cycQ_spec p σ (tateRoot_pow _)

end KummerRoot

attribute [local irreducible] CxSh.god CxSh.Arrow.rg Cx.Hom.H Cell.coh Cell.cohNat

namespace Et
open KummerRoot Deep Arith.Local

variable {X Y : Scheme.{0}} (π : X ⟶ Sp qbar) (p : ℕ) [Fact p.Prime]

/-- Integral adic Kummer class of a unit (coordinates for ℤ_p(1) via `tateRoot`). -/
def kummerZ (u : Γ(X, ⊤)ˣ) : cohomZ X p 1 where
  val n := ((tateZeta (p^n)).sp.pull π).kummer u
  compat {m n} h := by
    have e := ((tateZeta (p^n)).sp.pull π).kummer_lower u (pow_dvd_pow p h)
    rw [lower_pull, lower_sp, lower_tateZeta] at e
    exact e.symm

lemma kummerZ_apply (u : Γ(X, ⊤)ˣ) (n : ℕ) :
    kummerZ π p u n = ((tateZeta (p^n)).sp.pull π).kummer u := rfl

lemma kummerZ_mul (u v : Γ(X, ⊤)ˣ) :
    kummerZ π p (u * v) = kummerZ π p u + kummerZ π p v :=
  ATower.Lim.ext fun _ => kummer_mul ..

lemma pullZ_kummerZ (f : Y ⟶ X) (u : Γ(X, ⊤)ˣ) :
    pullZ p 1 f (kummerZ π p u) = kummerZ (f ≫ π) p (f.unitMap u) :=
  ATower.Lim.ext fun _ => pull_kummer ..

lemma kummerZ_twist (σ : GQ) (u : Γ(X, ⊤)ˣ) :
    (cycQ p σ).val • kummerZ (π ≫ Sp.map σ.toAlgHom.toRingHom) p u =
      kummerZ π p u := by
  refine ATower.Lim.ext fun n => ?_
  rw [ATower.Lim.smul_apply, kummerZ_apply, kummerZ_apply, KummerRoot.pull_comp,
    pull_sp, map_tateZeta, ← twist_sp, ← twist_pull, kummer_twist]
  let b := Units.map (PadicInt.toZModPow n).toMonoidHom (cycQ p σ)
  change b.val • ((b⁻¹).val • (_ : cohom (ZMod (p^n)) X 1)) = _
  rw [smul_smul, Units.mul_inv, one_smul]

end Et

/-! ## Operations in geometric integral étale cohomology -/

namespace EtCycle
open Cell Arith.Local

variable {k : Type} [Field k] (s : k →+* qbar) (p : ℕ) [Fact p.Prime]
    {X Y D E : SchFT k} {i j l : ℤ}

abbrev H (X : SchFT k) (i : ℤ) := (single X).geomETZ s p i
abbrev Pair (a : D ⟶ X) (i : ℤ) := (Cell.pair a).geomETZ s p i

def pull (f : X ⟶ Y) : H s p Y i →ₗ[ℤ_[p]] H s p X i :=
  geomETZpull s p i (singleMap f)

def square {a : D ⟶ X} {b : E ⟶ Y} {f : X ⟶ Y} {g : D ⟶ E} (h : a ≫ f = g ≫ b) :
    Pair s p b i →ₗ[ℤ_[p]] Pair s p a i :=
  geomETZpull s p i (pairMap a b g f h.symm)

def boundary (a : D ⟶ X) (h : i+1=j) : H s p D i →ₗ[ℤ_[p]] Pair s p a j :=
  geomETZδ s p (singleMap a) h

def forgetPair (a : D ⟶ X) : Pair s p a i →ₗ[ℤ_[p]] H s p X i :=
  geomETZpull s p i (inCone (singleMap a))

def cup (h : i+j=l) : H s p X i →ₗ[ℤ_[p]] H s p X j →ₗ[ℤ_[p]] H s p X l :=
  ((Et.cupZ p h).compl₁₂ (single_geomETZ s p X i).toLinearMap
    (single_geomETZ s p X j).toLinearMap).compr₂
   (single_geomETZ s p X l).symm.toLinearMap

def one (X : SchFT k) : H s p X 0 :=
  (single_geomETZ s p X 0).symm (Et.oneZ _ p)

def kummer (u : Γ(X.X, ⊤)ˣ) : H s p X 1 :=
  (single_geomETZ s p X 1).symm
    (Et.kummerZ (X.baseChange (Sp.map s)).π p ((X.cart (Sp.map s)).hom.unitMap u))

lemma raw_cup (h : i+j=l) (x : H s p X i) (y) :
    single_geomETZ s p X l (cup s p h x y) =
      Et.cupZ p h (single_geomETZ s p X i x) (single_geomETZ s p X j y) :=
  LinearEquiv.apply_symm_apply ..

lemma raw_one :
    single_geomETZ s p X 0 (one s p X) = Et.oneZ _ p :=
  LinearEquiv.apply_symm_apply ..

lemma raw_kummer (u : Γ(X.X, ⊤)ˣ) :
    single_geomETZ s p X 1 (kummer s p u) =
      Et.kummerZ (X.baseChange (Sp.map s)).π p ((X.cart (Sp.map s)).hom.unitMap u) :=
  LinearEquiv.apply_symm_apply ..

lemma pull_kummer (f : X ⟶ Y) (u : Γ(Y.X, ⊤)ˣ) :
    pull s p f (kummer s p u) = kummer s p (f.hom.unitMap u) := by
  apply (single_geomETZ s p X 1).injective
  rw [pull, single_geomETZ_pull, raw_kummer, raw_kummer, Et.pullZ_kummerZ, SFT.Hom.over]
  rw [← Scheme.Hom.comp_unitMap, ← Scheme.Hom.comp_unitMap]; simp

/-! ## Classes -/

abbrev Supported (X : SchFT k) (Z : Closeds X.X) (i : ℤ) := Pair s p (X.complImm Z) i

def test (f : X ⟶ Y) {Z : Closeds X.X} {W : Closeds Y.X} (h : f.preclosed W ≤ Z) :
    Supported s p Y W i →ₗ[ℤ_[p]] Supported s p X Z i :=
  square s p (f.mapCompl_imm h).symm

open SFT

/-- Normalizing boundary condition in the affine chart at zero. -/
def IsOrigin (x : Pair s p (plineChart k 1) 2) : Prop :=
  square s p (pline_overlap_comm k) x =
    boundary s p (Gm.toA1 k) rfl (kummer s p (Gm.coord k))

/-- Orientation of zero in the projective line. -/
def origin : Pair s p (plineChart k 1) 2 :=
  Classical.epsilon (IsOrigin s p)

/-- Class of a point in the projective line. -/
def generator : H s p (pline (Sp k)) 2 :=
  forgetPair s p _ (origin s p)

/-- Product of projective line classes. -/
def product : (a : ℕ) → H s p (probe (Sp k) a) (2*a)
  | 0 => one s p _
  | a+1 => cup s p (by omega)
      (pull s p (fst _ (probe (Sp k) a)) (generator s p))
      (pull s p (snd _ _) (product a))

lemma product_zero : product s p 0 = one s p _ := by rw [product]

lemma product_succ (a : ℕ) : product s p (a+1) =
    cup s p (by omega)
      (pull s p (fst _ (probe (Sp k) a)) (generator s p))
      (pull s p (snd _ _) (product s p a)) := by rw [product]

/-- Orientation of zero in the product of projective lines. -/
def point (a : ℕ) :
    Supported s p (probe (Sp k) a) (probeSupport _ _) (2*a) :=
  Classical.epsilon fun x => forgetPair s p _ x = product s p a

end EtCycle

end OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.SFT.Cycles

open OAI.NumberTheory.Transcendence EtCycle

variable {k : Type} [Field k] {X : SchFT k} {a : ℕ}

/-- Normalization on smooth patches by pullback from a product of projective lines. -/
def IsEtClass (c : X.Cycles a) (s : k →+* qbar) (p : ℕ) [Fact p.Prime] (Z : Closeds X.X)
    (x : Supported s p X Z (2*a)) : Prop :=
  ∀ t : X.ProbeTest a Z,
    test s p t.u le_rfl x = c.coeff t.x • test s p t.v t.vle (point s p a)

/-- Supported geometric étale cycle class in Tate coordinates via `tateRoot`.
As with `bettiClass`, uniqueness and normalization are asserted for smooth X,
Z of codimension ≥ a. If c is not supported on Z this gives the class
of its part supported there. -/
def etClass (c : X.Cycles a) (s : k →+* qbar) (p : ℕ) [Fact p.Prime] (Z : Closeds X.X) :
    Supported s p X Z (2*a) :=
  Classical.epsilon (c.IsEtClass s p Z)

end AlgebraicGeometry.SFT.Cycles

namespace OAI.NumberTheory.Transcendence

open EtCycle SFT Cell Arith.Local MumfordTate

/-- Normalizations, integral comparison and Galois transport for cycle classes. -/
class CycleEtKit : Prop where
  origin_iff {k : Type} [Field k] (s : k →+* qbar) (p : ℕ) [Fact p.Prime] (x) :
      IsOrigin s p x ↔ x = origin s p
  point_iff {k : Type} [Field k] (s : k →+* qbar) (p : ℕ) [Fact p.Prime]
      (a : ℕ) (x : Supported s p (probe (Sp k) a) (probeSupport _ _) (2*a)) :
      forgetPair s p _ x = product s p a ↔ x = point s p a
  class_iff {k : Type} [Field k] {X : SchFT k} [Smooth X.π] {a : ℕ}
      (c : X.Cycles a) (s : k →+* qbar) (p : ℕ) [Fact p.Prime]
      {Z : Closeds X.X} (hz : X.CodimGE a Z) (x) :
      c.IsEtClass s p Z x ↔ x = c.etClass s p Z
  compare {k : Type} [Field k] {X : SchFT k} [Smooth X.π] {a : ℕ}
      (c : X.Cycles a) {s : k →+* ℂ} (hs : LandsIn s qbar) (p : ℕ) [Fact p.Prime]
      {Z : Closeds X.X} (hz : X.CodimGE a Z) :
      (Cell.pair (X.complImm Z)).geomBETZ hs p (2*a)
        ((pairB (Sp.pt s) ℤ (2*a) _).symm (c.bettiClass s Z)) = c.etClass hs.lift p Z
  transport {k : Type} [Field k] {X : SchFT k} [Smooth X.π] {a : ℕ}
      (c : X.Cycles a) {s t : k →+* qbar}
      (σ : GQ) (h : ∀ x, σ (s x) = t x) (p : ℕ) [Fact p.Prime]
      {Z : Closeds X.X} (hz : X.CodimGE a Z) :
      (cycQ p σ).val ^ a •
        (Cell.pair (X.complImm Z)).geomETZconj σ h p (2*a)
          (c.etClass s p Z) = c.etClass t p Z

end OAI.NumberTheory.Transcendence

/-! ## Normalization for the multiplicative group -/

namespace AlgebraicGeometry.Gm

open OAI.NumberTheory.Transcendence Cell Arith.Local KummerRoot Deep

attribute [local implicit_reducible] SFT.forget
variable {L L' : Type} [CommRing L] [CommRing L']
    (ι : qbar →+* L) (ι' : qbar →+* L') (p : ℕ) [Fact p.Prime]

attribute [local irreducible] CxSh.god CxSh.Arrow.rg Cx.Hom.H Cell.coh Cell.cohNat

/-- Kummer class of the coordinate. -/
def kummerZ : (single (Gm L)).ETZ p 1 :=
  (singleETZX (SFT.forget _) p 1 (Gm L)).symm
    (Et.kummerZ ((Gm L).π ≫ Sp.map ι) p (coord L))

lemma singleETZX_kummerZ :
    singleETZX (SFT.forget _) p 1 (Gm L) (kummerZ ι p) =
      Et.kummerZ ((Gm L).π ≫ Sp.map ι) p (coord L) :=
  LinearEquiv.apply_symm_apply ..

lemma singleEX_kummerZ (n : ℕ) :
    singleEX (SFT.forget _) _ 1 (Gm L) (kummerZ ι p n) =
      (((tateZeta (p^n)).map ι).sp.pull (Gm L).π).kummer (coord L) := by
  change singleETZX (SFT.forget _) p 1 (Gm L) (kummerZ ι p) n = _
  rw [singleETZX_kummerZ, Et.kummerZ_apply, pull_comp, pull_sp]

lemma pull_kummerZ (f : L →+* L') (σ : GQ) (w : ∀ x, f (ι x) = ι' (σ x)) :
    (cycQ p σ).val •
      (Along.singleCart (cart (Sp.map f))).pullETZ p 1 (kummerZ ι p) =
      kummerZ ι' p := by
  have e := congrArg ATower.Hom.lim (Along.singleEtTowerX_pullEtTower p 1
    (cart (Sp.map f)).hom (cart (Sp.map f)).over)
  erw [ATower.Hom.comp_lim, ATower.Hom.comp_lim] at e
  have e' : singleETZX (SFT.forget _) p 1 (Gm L')
      ((Along.singleCart (cart (Sp.map f))).pullETZ p 1 (kummerZ ι p)) =
      Et.pullZ p 1 (cart (Sp.map f)).hom
        (singleETZX (SFT.forget _) p 1 (Gm L) (kummerZ ι p)) :=
    DFunLike.congr_fun e _
  have h : Sp.map f ≫ Sp.map ι = Sp.map ι' ≫ Sp.map σ.toAlgHom.toRingHom := by
    rw [← Sp.map_comp, ← Sp.map_comp]; exact congrArg Sp.map (RingHom.ext w)
  apply (singleETZX (SFT.forget _) p 1 (Gm L')).injective
  rw [map_smul, e', singleETZX_kummerZ, singleETZX_kummerZ, Et.pullZ_kummerZ,
    cart_coord, ← Category.assoc, SFT.Cart.over, Category.assoc, h,
    ← Category.assoc, Et.kummerZ_twist]

end AlgebraicGeometry.Gm

namespace AlgebraicGeometry.Gm

open OAI.NumberTheory.Transcendence Cell Arith.Local KummerRoot Deep

variable {L : Type} [Field L] [IsAlgClosed L] (ι : qbar →+* L) (p : ℕ) [Fact p.Prime]

attribute [local irreducible] CxSh.god CxSh.Arrow.rg Cx.Hom.H Cell.coh Cell.cohNat
attribute [local implicit_reducible] SFT.forget

lemma BETZ_eq_kummerZ [ArtinKit] (s : (Sp L).pt ℂ)
    (h : ∀ n : ℕ, s.toRingHom (ι (tateRoot (p^n))) = tateRoot (p^n)) :
    (single (Gm L)).BETZ s p 1 (hbBasis s ℤ ()) = kummerZ ι p := by
  apply (singleETZX (SFT.forget _) p 1 (Gm L)).injective
  refine ATower.Lim.ext fun n =>
    (Arch.bijective_EB (Gm L) s (p^n) 1).1 ((bettiEquiv s).injective ?_)
  rw [single_EB_BETZ, bettiEquiv_post]
  change algebraMap ℤ _ (hbEquiv s ℤ _) =
    bettiEquiv s (Arch.EB _ _ _ _ (singleEX _ _ _ _ (kummerZ ι p n)))
  rw [hbEquiv_hbBasis, map_one, singleEX_kummerZ, Arch.EB_kummer_standard]
  rw [ζ_map, ζ_tateZeta, h, coe_tateRoot]

end AlgebraicGeometry.Gm
