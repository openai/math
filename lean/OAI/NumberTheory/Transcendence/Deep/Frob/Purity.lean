module

public import OAI.NumberTheory.Transcendence.Deep.Frob.BaseChange
public import OAI.NumberTheory.Transcendence.Deep.Frob.Special
public import OAI.NumberTheory.Transcendence.Deep.Weil.DeRhamSpec
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Purity of rational Frobenius

Invoke the Weil argument. Over a large unramified adic ring
with geometric residue field, the crystalline operations give
actions of special maps on de Rham cohomology of lifts, respecting
cup product. For a smooth projective scheme over ℤp the special
Frobenius action agrees with the absolute operation over ℤp on
classes from there. Thus its action on complex cohomology agrees
with the rational operator after choosing a scalar embedding.

We need purity for individual smooth projective pieces; the use
in larger diagrams with weights proceeds elsewhere.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Module (Basis)

namespace IsBC

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R X] [Module S Y] [Module T Z]

variable {σ : R →+* S} {τ : S →+* T} {f : X → Y}

/-- Factorization through another scalar extension, with operators. -/
lemma endo_factor (h : IsBC σ f) {g : X → Z} (k : IsBC (τ.comp σ) g)
    (x : Module.End R X) (y : Module.End S Y) (z : Module.End T Z)
    (hy : ∀ a, y (f a) = f (x a)) (hz : ∀ a, z (g a) = g (x a)) :
    ∃ l : Y → Z, IsBC τ l ∧ ∀ b, z (l b) = l (y b) := by
  obtain ⟨l, hl⟩ := h.exists_liftₛₗ τ k.linearMap
  change ∀ a, l (f a) = g a at hl
  have e : z.comp l = l.comp y := h.ext (by simp [hy, hl, hz])
  exact ⟨l, h.of_comp l (k.congr rfl (fun a => (hl a).symm)), DFunLike.congr_fun e⟩

lemma endo_charpoly (h : IsBC σ f)
    [Module.Finite R X] [Module.Free R X] [Module.Finite S Y] [Module.Free S Y]
    (x : Module.End R X) (y : Module.End S Y) (hy : ∀ a, y (f a) = f (x a)) :
    y.charpoly = x.charpoly.map σ := by
  let := σ.toAlgebra
  change IsBC (algebraMap R S) f at h
  have m : y = h.equiv.conj (x.baseChange S) := h.ext (by simp [hy, equiv_symm_apply])
  rw [m, LinearEquiv.charpoly_conj, LinearMap.charpoly_baseChange]
  rfl

end IsBC

namespace Deep.Weil

open Crys Arith.Local

/-- Additional data for using local purity with crystalline operations. -/
structure Setup (S : Setting) where
  [domain : IsDomain S.O]
  [charZero : CharZero S.O]
  [complete : IsAdicComplete (powerIdeal S.p S.O) S.O]
  ker : RingHom.ker S.σ = powerIdeal S.p S.O
  r : Power S.p S.O
  ι : ℤ_[S.p] →+* S.O
  flat : ι.Flat
  τ : S.O →+* ℂ
  τ_flat : τ.Flat
  ν : ℚ_[S.p] →+* ℂ
  eq : τ.comp ι = ν.comp (algebraMap ℤ_[S.p] ℚ_[S.p])

section

variable {p : ℕ} [Fact p.Prime]

local notation "K" => completedUnram p
local notation "R" => integers K
local notation "k" => res K

attribute [local instance] ZMod.algebra

lemma stdSetting_alg : Algebra.IsAlgebraic (ZMod p) k := by
  have : IsScalarTower (ZMod p) (res ℚ_[p]) k :=
    .of_algebraMap_eq' (Subsingleton.elim ..)
  have : Algebra.IsAlgebraic (res ℚ_[p]) k :=
    .tower_bot _ _ (res ℂ_[p])
  exact .trans _ (res ℚ_[p]) _

@[implicit_reducible]
def stdSetting (hp : 2 < p) : Setting where
  p := p
  «k» := k
  alg := stdSetting_alg
  two := by
    have h : (↑(2 : ℕ) : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff _ p]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hp
    simpa using h
  O := R
  σ := IsLocalRing.residue _
  surj := IsLocalRing.residue_surjective

private lemma field_flat {A B : Type*} [Field A] [CommRing B] (e : A →+* B) : e.Flat := by
  let := e.toAlgebra
  exact Module.Flat.of_free (M := B) («R» := A)

lemma stdSetup (hp : 2 < p) : Nonempty (Setup (stdSetting hp)) := by
  obtain ⟨g, hg⟩ := exists_geoFrob p
  obtain ⟨f⟩ := PP.nonempty_cp (p := p)
  let e : K →+* ℂ := f.comp (algebraMap _ _)
  have hs : (algebraMap R K).Flat := by
    change Module.Flat R K
    exact IsLocalization.flat _ (nonZeroDivisors R)
  have hinj : Function.Injective (algebraMap ℤ_[p] R) := by
    intro a b h
    have e := congrArg (fun x : R => (x : K)) h
    change algebraMap ℤ_[p] K a = algebraMap ℤ_[p] K b at e
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K,
      IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K] at e
    exact IsFractionRing.injective ℤ_[p] ℚ_[p] ((algebraMap ℚ_[p] K).injective e)
  have torsionFree : Module.IsTorsionFree ℤ_[p] R := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro a x hx
    rw [Algebra.smul_def, mul_eq_zero] at hx
    exact hx.imp (fun e => hinj (e.trans (map_zero _).symm)) id
  have hflat : Module.Flat ℤ_[p] R := inferInstance
  exact ⟨{
    domain := inferInstanceAs (IsDomain R)
    charZero := inferInstanceAs (CharZero R)
    complete := inferInstanceAs (IsAdicComplete (Ideal.span {(p : R)}) R)
    ker := IsLocalRing.ker_residue.trans (unramNorm_completedUnram p).maximalIdeal_eq
    r := ⟨MulSemiringAction.toRingHom (GQp p) R g⁻¹, hg.dvd_completedUnram⟩
    ι := algebraMap ℤ_[p] R
    flat := show (algebraMap ℤ_[p] R).Flat from RingHom.flat_algebraMap_iff.mpr hflat
    τ := e.comp (algebraMap R K)
    τ_flat := hs.comp (field_flat e)
    ν := e.comp (algebraMap ℚ_[p] K)
    eq := by
      apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply]
      change e (algebraMap R K (algebraMap ℤ_[p] R x)) =
        e (algebraMap ℚ_[p] K (algebraMap ℤ_[p] ℚ_[p] x))
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply _ ℚ_[p]]
  }⟩

end

namespace Setup

variable {S : Setting} (s : Setup S)

def reduction (s : Setup S) : Crys.Red S.p S.O S.k := ⟨S.σ, S.surj, s.ker⟩

variable {X : SchFT ℤ_[S.p]} {Y : SchFT S.O}

private lemma cart_factor {R T U : Scheme.{0}} {u : R ⟶ T} {v : T ⟶ U} {w : R ⟶ U}
    {A : SFT R} {B : SFT T} {C : SFT U}
    (a : SFT.Cart w A C) (b : SFT.Cart v B C) (e : u ≫ v = w) :
    ∃ c : SFT.Cart u A B, c.hom ≫ b.hom = a.hom := by
  subst w
  let i := a.iso ((B.cart u).comp b)
  refine ⟨((SFT.Cart.ofIso i).comp (B.cart u)).cast (Category.id_comp _), ?_⟩
  rw [SFT.Cart.cast_hom, SFT.Cart.comp_hom, Category.assoc]
  exact a.iso_hom ((B.cart u).comp b)

lemma prime [Smooth X.π] [IsProjective X.π]
    (a : SFT.Cart (Sp.map s.ι) Y X) :
    ∃ f : special Y ⟶ special Y, FrobForm f 1 ∧
      f.hom ≫ (specCart Y).hom ≫ a.hom =
        (special Y).X.frobenius S.p ((special Y).natCast_zero S.p s.reduction.zero) ≫
          (specCart Y).hom ≫ a.hom := by
  let u := Sp.map (algebraMap (ZMod S.p) S.k)
  let v := Sp.map (PadicInt.toZMod (p := S.p))
  let Z := X.baseChange v
  have e : u ≫ v = Sp.map S.σ ≫ Sp.map s.ι := by
    dsimp only [u, v]
    rw [← Sp.map_comp, ← Sp.map_comp]
    exact congrArg Sp.map (PadicInt.ext_recNil (by rw [s.reduction.zero]; exact IsNilpotent.zero) ..)
  have : Smooth Z.π := MorphismProperty.of_isPullback (X.cart v).pb inferInstance
  have : IsProjective Z.π := MorphismProperty.of_isPullback (X.cart v).pb inferInstance
  obtain ⟨c, hc⟩ := cart_factor ((specCart Y).comp a) (X.cart v) e
  change SFT.Cart u (special Y) Z at c
  refine ⟨c.liftMap c Z.frob, .of_primeField (c.comm_liftMap ..), ?_⟩
  rw [SFT.Cart.comp_hom] at hc
  rw [← hc, ← Category.assoc, SFT.Cart.liftMap_hom]
  rw [← Scheme.frobenius_naturality_assoc _ _
    (Z.natCast_zero S.p (CharP.cast_eq_zero ..)) c.hom]
  rfl

variable [AdicSpec] {o : Op} (m : o.Multiplicative)

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg Cx.H Cx.Pairing.H

def oExtension (s : Setup S) {o : Op} (m : o.Multiplicative) : OExtension S :=
  have := s.domain
  have := s.charZero
  have := s.complete
  {
    sp f i := Vertex.pull s.reduction o f i
    sp_red f _ := LinearMap.ext (fun x => Vertex.pull_red s.reduction o f x)
    sp_comp f g i := Vertex.pull_comp s.reduction o f g i
    sp_cup f _ _ _ h x y := Vertex.pull_cup s.reduction o m f h x y
  }

open Cell LogFam Geo PP
open Vertex (diag point)

abbrev starMap (X : SchFT ℤ_[S.p]) := (single point).map (diag X)

variable [EvalFacts]

def image (c : SFT.Cart (Sp.map s.ι) Y X) {i : ℤ} (x : (starMap X).HN i) : CC s.τ Y i :=
  baseO s.τ Y i <| Vertex.iso Y i <|
    pullH (Vertex.cart c) _ _ ((single point).mapN (diag X) i x)

omit [AdicSpec] in
lemma image_bc [Smooth X.π] [IsProjective X.π]
    (c : SFT.Cart (Sp.map s.ι) Y X) (i : ℤ) :
    IsBC (s.ν.comp (algebraMap ℤ_[S.p] ℚ_[S.p])) (s.image c (i := i)) := by
  rw [← s.eq]
  exact (baseO_bc s.τ_flat Y i).comp <|
    (IsBC.of_linearEquiv (Vertex.iso Y i)).comp <|
    ((Vertex.good X).bcH s.flat (Vertex.cart c) (single point) i).comp <|
    IsBC.of_linearEquiv ((single point).mapN (diag X) i)

variable [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]

/-- An endomorphism of the special fiber which acts as absolute Frobenius
on the image coming from the smaller base. -/
lemma image_prime (c : SFT.Cart (Sp.map s.ι) Y X) :
    ∃ f : special Y ⟶ special Y, FrobForm f 1 ∧
      ∀ (i) (ψ : AbsPhi o (Power.zp S.p) (diag X) (single point) i) (x),
      ((s.oExtension m).extend s.τ_flat).sp f i (s.image c x) =
        s.image c (ψ.φN x) := by
  have := s.domain
  have := s.charZero
  have := s.complete
  obtain ⟨f, hf, e⟩ := s.prime c
  refine ⟨f, hf, fun i ψ x => ?_⟩
  rw [image, image, OExtension.extend_baseO, AbsPhi.mapN_φN]
  exact congrArg (baseO s.τ Y i) (Vertex.pull_prime s.reduction o s.r c f e ψ _)

variable [DRComparison]
variable {Z : Cell (SchFT ℚ_[S.p])} {pp : PP} [pp.Basic]
variable {a : Along Z (starMap X) (Sp.map (algebraMap ℤ_[S.p] ℚ_[S.p]))}

lemma transfer (c : SFT.Cart (Sp.map s.ι) Y X) (ha : a.IsCart) :
    ∃ f : special Y ⟶ special Y, FrobForm f 1 ∧
      ∀ (i) [Module.Finite ℚ_[S.p] (Z.HD i)] [Module.Finite ℂ (CC s.τ Y i)]
        (r : pp.RationalPhi o a i),
        let t := ((s.oExtension m).extend s.τ_flat).sp f i
        Function.Injective t ∧ t.charpoly = r.φ.charpoly.map s.ν := by
  obtain ⟨f, hf, h⟩ := s.image_prime m c
  refine ⟨f, hf, ?_⟩
  intro i _ _ r t
  obtain ⟨l, bc, e⟩ :=
    (generic_isBC (Vertex.good X) ha i).endo_factor
      (s.image_bc c i) r.absPhi.φN r.φ t r.compat (h i r.absPhi)
  exact ⟨IsBC.map_injective r.φ t bc bc e r.is_injective (field_flat _),
    bc.endo_charpoly r.φ t e⟩

include s m in
lemma singleton [CPurity] (hi : pp.Integral o) (ha : a.IsCart)
    {i : ℤ} (r : pp.RationalPhi o a i)
    [Module.Finite ℚ_[S.p] (Z.HD i)] :
    Pure i r.φ.charpoly := by
  let Y := X.baseChange (Sp.map s.ι)
  let c : SFT.Cart (Sp.map s.ι) Y X := X.cart _
  have : Smooth Y.π := MorphismProperty.of_isPullback c.pb inferInstance
  have : IsProjective Y.π := MorphismProperty.of_isPullback c.pb inferInstance
  have := generic_finite (Vertex.good X) ha 0
  have := CC_finite s.τ Y 0
  have := CC_finite s.τ Y i
  obtain ⟨r0⟩ := hi.rationalPhi (Vertex.good X) ha 0
  obtain ⟨f, hf, h⟩ := s.transfer m (pp := pp) c ha
  have q := CPurity.roots _ (by decide : 0 < 1) hf (h 0 r0).1 i
  rw [pow_one, (h i r).2] at q
  obtain ⟨g, hg⟩ := q.1
  refine ⟨g, Polynomial.map_injective s.ν s.ν.injective ?_, ?_⟩
  · rw [Polynomial.map_map, ← hg, Subsingleton.elim (s.ν.comp _) (algebraMap ℚ ℂ)]
  · rw [hg]
    exact q.2

end Setup
end Deep.Weil

namespace Deep.PP

open Weil Crys Cell LogFam Geo

variable [AdicSpec] [EvalFacts] [DRComparison] [CPurity]

variable {J : Type} [SmallCategory J] {pp : PP} [pp.Basic] {o : Op}

lemma pure_setup {S : Setting} (s : Setup S)
    (hi : pp.Integral o) (m : o.Multiplicative)
    {D : J ⥤ SchFT ℤ_[S.p]} (h : Good D) {j : J}
    {Y : Cell (SchFT ℚ_[S.p])}
    {a : Along Y ((single j).map D) (Sp.map (algebraMap ℤ_[S.p] ℚ_[S.p]))}
    (ha : a.IsCart) {i : ℤ} (r : pp.RationalPhi o a i)
    [finite : Module.Finite ℚ_[S.p] (Y.HD i)] :
    Pure i r.φ.charpoly := by
  have := h.smooth j
  have := h.projective j
  let e : (single j).map D ≅ Setup.starMap (D.obj j) :=
    mapSingleIso _ _ ≪≫ (mapSingleIso _ _).symm
  have hc := ha.rcomp e.hom
  obtain ⟨r'⟩ := hi.rationalPhi (Vertex.good (D.obj j)) hc i
  rw [r.eq_φ r']
  exact s.singleton m hi hc r'

lemma Integral.absolute (hi : pp.Integral o) (m : o.Multiplicative) : pp.Absolute o where
  integral := hi
  rational h _ _ _ ha i := hi.rationalPhi h ha i
  pure := by
    intro p _ hp J _ D h j Y a ha i r I _ _ d
    have := generic_finite h ha i
    rw [LinearMap.charpoly_toMatrix]
    obtain ⟨s⟩ := stdSetup hp
    let mY : Module ℚ_[(stdSetting hp).p] (Y.HD i) :=
      inferInstanceAs (Module ℚ_[p] (Y.HD i))
    have hfin : Module.Finite ℚ_[(stdSetting hp).p] (Y.HD i) := generic_finite h ha i
    exact pure_setup (finite := hfin) s hi m h ha r

end Deep.PP
end OAI.NumberTheory.Transcendence
