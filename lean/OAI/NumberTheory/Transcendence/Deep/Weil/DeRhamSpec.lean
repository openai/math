module

public import OAI.NumberTheory.Transcendence.Deep.Weil.LocalPuritySpec
public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Pairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodPairing
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact

/-!
# Local purity interface for de Rham

`OExtension` (over the trait; input for crystal consumers),
`CExtension` (cohomology after extending coefficients),
`OExtension.extend` (given a flat map to ℂ), assembly node `CPurity`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Deep.Weil

open Geo

variable {R L : Type} [CommRing R] [CommRing L]

/-- The cup pairing of a space. -/
def dCup (A : DiffSpace) :
    (DiffSpace.derived.obj A).Pairing (DiffSpace.derived.obj A) (DiffSpace.derived.obj A) :=
  A.cdga.cup.rg

lemma dCup_map {A B : DiffSpace} (f : A ⟶ B) :
    (dCup B).Maps (dCup A)
      (DiffSpace.derived.map f) (DiffSpace.derived.map f) (DiffSpace.derived.map f) :=
  f.forms.cup.rg

lemma dCup_bilinear (A : DiffSpace) (s : A.Scalar R) :
    letI := DiffSpace.derived.scalar s
    (dCup A).Bilinear R :=
  letI := s.constMap.scalar
  s.constMap.cup_bilinear.rg

attribute [local irreducible]
  DiffSpace.derived LogFam.space LogFam.Map.space LogFam.spaceScalar
attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

/-- Ordinary de Rham cohomology on schemes (naïve theory). -/
abbrev CO (X : SchFT R) (i : ℤ) := ((N R).obj (op X)).H i

def pullO {X Y : SchFT R} (f : X ⟶ Y) (i : ℤ) :
    CO Y i →ₗ[R] CO X i :=
  ((N R).map f.op).HLinear (Cx.ScalarF.linear _) i

def opair (X : SchFT R) :
    ((N R).obj (op X)).Pairing ((N R).obj (op X)) ((N R).obj (op X)) :=
  dCup ((naiveSpaces R).obj X)

lemma opair_bilinear (X : SchFT R) : (opair X).Bilinear R :=
  dCup_bilinear _ ((naiveScalars R).app X)

def cupO {X : SchFT R} {i j k : ℤ} (h : i+j=k) :
    CO X i →ₗ[R] CO X j →ₗ[R] CO X k :=
  (opair X).HLinear (opair_bilinear X) h

lemma cupO_apply {X : SchFT R} {i j k : ℤ} (h : i+j=k) (x : CO X i) (y : CO X j) :
    cupO h x y = (opair X).H h x y := rfl

def baseO (σ : R →+* L) (X : SchFT R) (i : ℤ) :
    CO X i →ₛₗ[σ] CO (X.baseChange (Sp.map σ)) i :=
  ((Nbase σ).app (op X)).HSemilinear (Nbase_semi σ _) i

lemma baseO_pullO (σ : R →+* L) {X Y : SchFT R} (f : X ⟶ Y) (i : ℤ) (x : CO Y i) :
    baseO σ X i (pullO f i x) = pullO (f.baseChange (Sp.map σ)) i (baseO σ Y i x) := by
  have e := congrArg (fun g => g.H i x) ((Nbase σ).naturality f.op)
  simp only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] at e
  exact e.symm

lemma baseO_cupO (σ : R →+* L) {X : SchFT R} {i j k : ℤ} (h : i+j=k)
    (x : CO X i) (y : CO X j) :
    baseO σ X k (cupO h x y) = cupO h (baseO σ X i x) (baseO σ X j y) :=
  (dCup_map ((naiveSpacesBase σ).app X)).H (h := h) x y

lemma baseO_bc [LogFam.EvalFacts] {σ : R →+* L} (hσ : σ.Flat) (X : SchFT R) (i : ℤ) :
    IsBC σ (baseO σ X i) :=
  (LogFam.EvalFacts.ofSFT_rbc .all σ X (.inl hσ)).isBC i (.inl hσ)

lemma CO_finite [LogFam.EvalFacts] [IsNoetherianRing R]
    (X : SchFT R) [IsProjective X.π] (i : ℤ) :
    Module.Finite R (CO X i) :=
  (LogFam.EvalFacts.ofSFT_finite .all X inferInstance).finite i

private lemma bilinear_ext {A B C D E F : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [AddCommGroup E] [AddCommGroup F]
    [Module L A] [Module L B] [Module L C] [Module L D] [Module L E] [Module L F]
    {M P : Type} [AddCommGroup M] [AddCommGroup P] [Module R M] [Module R P]
    {σ : R →+* L} {u : M → A} {v : P → B} (hu : IsBC σ u) (hv : IsBC σ v)
    {a : A →ₗ[L] B →ₗ[L] C} {b : D →ₗ[L] E →ₗ[L] F}
    {f : A →ₗ[L] D} {g : B →ₗ[L] E} {h : C →ₗ[L] F}
    (H : ∀ x y, h (a (u x) (v y)) = b (f (u x)) (g (v y)))
    (x : A) (y : B) : h (a x y) = b (f x) (g y) :=
  have e : a.compr₂ h = b.compl₁₂ f g := hu.ext fun _ => hv.ext (H _)
  DFunLike.congr_fun (DFunLike.congr_fun e x) y

variable {S : Setting}

/-- A contravariant extension, allowing special morphisms,
of ordinary de Rham cohomology on smooth projectives over the trait. -/
structure OExtension (S : Setting) where
  sp {X Y : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    (f : special X ⟶ special Y) (i : ℤ) :
    CO Y i →ₗ[S.O] CO X i
  sp_red {X Y : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    (f : X ⟶ Y) (i : ℤ) :
    sp (red f) i = pullO f i
  sp_comp {X Y Z : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    [Smooth Z.π] [IsProjective Z.π]
    (f : special X ⟶ special Y) (g : special Y ⟶ special Z) (i : ℤ) :
    sp (f ≫ g) i = sp f i ∘ₗ sp g i
  sp_cup {X Y : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    (f : special X ⟶ special Y) {i j k : ℤ} (h : i+j=k)
    (x : CO Y i) (y : CO Y j) :
    sp f k (cupO h x y) = cupO h (sp f i x) (sp f j y)

abbrev CC (τ : S.O →+* ℂ) (X : SchFT S.O) (i : ℤ) := CO (fiber τ X) i

lemma CC_finite [LogFam.EvalFacts] (τ : S.O →+* ℂ) (X : SchFT S.O)
    [IsProjective X.π] (i : ℤ) :
    Module.Finite ℂ (CC τ X i) :=
  have : IsProjective (fiber τ X).π := .of_isPullback (X.cart _).pb inferInstance
  CO_finite _ _

/-- Similar extension, for cohomology after a map to ℂ. -/
structure CExtension (τ : S.O →+* ℂ) where
  sp {X Y : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    (f : special X ⟶ special Y) (i : ℤ) :
    CC τ Y i →ₗ[ℂ] CC τ X i
  sp_red {X Y : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    (f : X ⟶ Y) (i : ℤ) :
    sp (red f) i = pullO (f.baseChange (Sp.map τ)) i
  sp_comp {X Y Z : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    [Smooth Z.π] [IsProjective Z.π]
    (f : special X ⟶ special Y) (g : special Y ⟶ special Z) (i : ℤ) :
    sp (f ≫ g) i = sp f i ∘ₗ sp g i
  sp_cup {X Y : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    (f : special X ⟶ special Y) {i j k : ℤ} (h : i+j=k)
    (x : CC τ Y i) (y : CC τ Y j) :
    sp f k (cupO h x y) = cupO h (sp f i x) (sp f j y)

/-- Local purity for the action of such an extension. -/
class CPurity : Prop where
  roots {S : Setting} {τ : S.O →+* ℂ} (E : CExtension τ)
    {X : SchFT S.O} [Smooth X.π] [IsProjective X.π]
    {f : special X ⟶ special X} {n : ℕ}
    (hn : 0 < n) (hf : FrobForm f n)
    (h0 : Function.Injective (E.sp f 0))
    (i : ℤ) [Module.Finite ℂ (CC τ X i)] :
    WeilRoots (S.p ^ n) i (E.sp f i).charpoly

theorem CPurity.prime [CPurity] {τ : S.O →+* ℂ} (E : CExtension τ)
    {X : SchFT S.O} [Smooth X.π] [IsProjective X.π]
    {Y : SchFT (ZMod S.p)} [Smooth Y.π] [IsProjective Y.π]
    {u : Sp S.k ⟶ Sp (ZMod S.p)} {c : SFT.Cart u (special X) Y}
    {f : special X ⟶ special X} (h : c.Comm c f Y.frob)
    (h0 : Function.Injective (E.sp f 0))
    (i : ℤ) [Module.Finite ℂ (CC τ X i)] :
    WeilRoots S.p i (E.sp f i).charpoly := by
  simpa only [pow_one] using roots E (by decide : 0 < 1) (FrobForm.of_primeField h) h0 i

namespace OExtension

variable [LogFam.EvalFacts] (E : OExtension S)
  {τ : S.O →+* ℂ} (hτ : τ.Flat)
  {X Y : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]

include hτ

def spC (f : special X ⟶ special Y) (i : ℤ) :
    CC τ Y i →ₗ[ℂ] CC τ X i :=
  (baseO_bc hτ Y i).lift ((baseO τ X i).comp (E.sp f i))

lemma spC_baseO (f : special X ⟶ special Y) (i : ℤ) (x : CO Y i) :
    E.spC hτ f i (baseO τ Y i x) = baseO τ X i (E.sp f i x) :=
  (baseO_bc hτ Y i).lift_apply _ x

lemma spC_cup (f : special X ⟶ special Y) {i j k : ℤ} (h : i+j=k)
    (x : CC τ Y i) (y : CC τ Y j) :
    E.spC hτ f k (cupO h x y) = cupO h (E.spC hτ f i x) (E.spC hτ f j y) := by
  refine bilinear_ext (baseO_bc hτ Y i) (baseO_bc hτ Y j) ?_ x y
  intro a b
  rw [← baseO_cupO, spC_baseO, spC_baseO, spC_baseO, E.sp_cup, baseO_cupO]

/-- Extend a cohomology operation along a flat map to ℂ. -/
def extend : CExtension τ where
  sp := E.spC hτ
  sp_comp f g i := (baseO_bc hτ _ i).ext (fun x => by
    rw [LinearMap.comp_apply, spC_baseO, spC_baseO, spC_baseO, E.sp_comp, LinearMap.comp_apply])
  sp_red f i := (baseO_bc hτ _ i).ext (fun x => by rw [spC_baseO, E.sp_red, baseO_pullO])
  sp_cup := E.spC_cup hτ

lemma extend_baseO (f : special X ⟶ special Y) (i : ℤ) (x : CO Y i) :
    (E.extend hτ).sp f i (baseO τ Y i x) = baseO τ X i (E.sp f i x) :=
  E.spC_baseO hτ f i x

end OExtension

end OAI.NumberTheory.Transcendence.Deep.Weil
