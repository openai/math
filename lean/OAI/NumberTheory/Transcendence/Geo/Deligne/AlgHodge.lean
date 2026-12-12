module

public import OAI.NumberTheory.Transcendence.Geo.Log.Compact
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HD
import OAI.NumberTheory.Transcendence.Geo.Deligne.ExtendExact
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Vanish
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# The algebraic Hodge filtration

Defined first at the level of complexes (`dRF`) by extension of logarithmic
forms of degrees ≥ p. Then `Cell.FD` is the resulting filtration on `HD`.

Includes computations of `HD` via logarithmic forms on cells (`fromLog`) and
on single SNC pairs (`singleFromLog`). Here we record only the formal properties;
isomorphism assertions come later.

For performance some defs are marked irreducible (as in HD); also consider the
irreducibility recipe in Geo.Log.Compact.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Deligne DiffSpace

attribute [local irreducible]
  extend
  derived sections into
  derivedF DiffSpace.sectionsF incF leF intoF incΓF leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
attribute [local implicit_reducible] SnPair.openF SnPair.baseChangeFunctor SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

variable {K L M : Type} [Field K] [Field L] [Field M]

section

variable {P : (SNC K)ᵒᵖ ⥤ Cx} {Q : (SchFT K)ᵒᵖ ⥤ Cx} {Q' : (SchFT K)ᵒᵖ ⥤ Cx}

/-- Same as app; preferred to avoid defeq cost across restricted functor. -/
abbrev Cx.NatX.snAt (a : Cx.NatX P ((SnPair.openF (Sp K)).op ⋙ Q)) (X : SNC K) :
    P.obj (op X) ⟶ₖ Q.obj (op X.U) :=
  a.app (op X)

lemma Cx.NatX.snAt_comp (a : Cx.NatX P (restrictBasis Q))
    (b : Cx.NatX Q Q') (X : SNC K) :
    ((restrictMap b).comp a).snAt X = (b.app (op X.U)).comp (a.snAt X) :=
  rfl

end


namespace Geo

variable (K)

def LogToD : Cx.NatX (Log K) (restrictBasis (dR K)) :=
  (restrictMap (dRunit K)).comp (LogOpen K)

lemma LogToD_linear : (LogToD K).Linear K :=
  fun _ => (dRunit_linear _).comp (LogOpen_linear _)

section

attribute [local semireducible] dRbase dRunit dR dRScalar
attribute [local implicit_reducible] dR dRScalar

lemma dR_isGE (X : (SchFT K)ᵒᵖ) : ((dR K).obj X).IsGE 0 :=
  extend_isGE (P := restrictBasis (N K)) (fun _ => N_isGE _) X

/-- The filtered de Rham complex. -/
def dRF (p : ℤ) : (SchFT K)ᵒᵖ ⥤ Cx.{1} :=
  extend (LogF K p)

attribute [local implicit_reducible] dRF

@[implicit_reducible]
def dRFScalar (p : ℤ) : Cx.ScalarF K (dRF K p) :=
  inferInstanceAs (Cx.ScalarF K (extend (LogF K p)))

instance (p : ℤ) : Cx.ScalarF K (dRF K p) := dRFScalar K p

lemma dRF_isGE (p : ℤ) (X : (SchFT K)ᵒᵖ) : ((dRF K p).obj X).IsGE p :=
  extend_isGE (LogF_isGE p) X

def dRinc (p : ℤ) : Cx.NatX (dRF K p) (dR K) :=
  extendMap ((LogOpen K).comp (Loginc K p))

lemma dRinc_linear (p : ℤ) : (dRinc K p).Linear K :=
  extendMap_linear fun _ => (LogOpen_linear _).comp (Loginc_linear p _)

lemma dRinc_qiso (h : (LogOpen K).Qiso) {p : ℤ} (hp : p ≤ 0) :
    (dRinc K p).Qiso :=
  extendMap_qiso fun _ => (h _).comp (Loginc_qiso hp _)

def dRle {p q : ℤ} (h : p ≤ q) : Cx.NatX (dRF K q) (dRF K p) :=
  extendMap (Logle K h)

lemma dRinc_le {p q : ℤ} (h : p ≤ q) :
    (dRinc K p).comp (dRle K h) = dRinc K q := by
  rw [dRle, dRinc, ← extendMap_comp, Cx.NatX.comp_assoc, Loginc_le]; rfl

def dRFunit (p : ℤ) : Cx.NatX (LogF K p) (restrictBasis (dRF K p)) :=
  Deligne.unit (LogF K p)

lemma dRFunit_linear (p : ℤ) : (dRFunit K p).Linear K :=
  unit_linear _

lemma dRinc_unit (p : ℤ) :
    (restrictMap (dRinc K p)).comp (dRFunit K p) =
      (LogToD K).comp (Loginc K p) := by
  rw [dRFunit, dRinc, unit_naturality, LogToD, dRunit, restrict_fullUnit]
  rfl

variable {K}

def dRFbase (σ : K →+* L) (p : ℤ) :
    Cx.NatX (dRF K p) ((SFT.baseChangeFunctor (Sp.map σ)).op ⋙ dRF L p) :=
  extendOver σ (logsBase (derivedF p) σ)

lemma dRFbase_semi (σ : K →+* L) (p : ℤ) : (dRFbase σ p).Semilinear σ :=
  extendOver_semilinear (logsBase_semi _ _)

lemma dRFbase_id (p : ℤ) (X : SchFT K) :
    (dRFbase (RingHom.id K) p).app (op X) =
      (dRF K p).map (ringIdIso X).hom.op :=
  extendOver_id (logsBase (derivedF p) _) (logsBase_id _) X

lemma dRFbase_comp (σ : K →+* L) (τ : L →+* M) (p : ℤ) (X : SchFT K) :
    ((dRFbase τ p).app (op (X.baseChange (Sp.map σ)))).comp ((dRFbase σ p).app (op X)) =
      ((dRF M p).map (X.baseChangeCompIso _ _ _ (Sp.map_comp τ σ).symm).hom.op).comp
        ((dRFbase (τ.comp σ) p).app (op X)) :=
  extendOver_comp (logsBase (derivedF p) σ) (logsBase (derivedF p) τ)
    (logsBase (derivedF p) _) (logsBase_comp _ σ τ) X

private lemma paste {A : Cx} {B : Cx} {C : Cx} {A' : Cx} {B' : Cx} {C' : Cx}
    {f : A ⟶ₖ B} {g : B ⟶ₖ C} {f' : A' ⟶ₖ B'} {g' : B' ⟶ₖ C'}
    {a : A ⟶ₖ A'} (b : B ⟶ₖ B') {c : C ⟶ₖ C'}
    (h : b.comp f = f'.comp a) (h' : c.comp g = g'.comp b) :
    (g'.comp f').comp a = c.comp (g.comp f) :=
  (congrArg g'.comp h.symm).trans (congrArg (fun x => Cx.Hom.comp x f) h'.symm)

lemma dRinc_base (σ : K →+* L) (p : ℤ) (X : SchFT K) :
    ((dRinc L p).app (op (X.baseChange (Sp.map σ)))).comp ((dRFbase σ p).app (op X)) =
      ((dRbase σ).app (op X)).comp ((dRinc K p).app (op X)) := by
  refine extendOver_square (logsBase (derivedF p) σ) (restrictOver (Nbase σ))
    ((LogOpen K).comp (Loginc K p)) ((LogOpen L).comp (Loginc L p)) (fun W => ?_) X
  simp only [Cx.NatX.comp_app]
  have h₁ := congrArg (fun u => Cx.NatX.app u (op W)) (logsMap_base (incF p) σ)
  have h₂ := logsOpen_base derived σ W
  exact paste ((logsBase derived σ).app (op W)) h₁ h₂

lemma dRFunit_base (σ : K →+* L) (p : ℤ) (X : SNC K) :
    ((dRFbase σ p).app (op X.U)).comp ((dRFunit K p).app (op X)) =
      ((dRFunit L p).app (op (X.baseChange (Sp.map σ)))).comp
        ((logsBase (derivedF p) σ).app (op X)) :=
  extendOver_unit (logsBase (derivedF p) σ) X

end

attribute [irreducible] dRF dRFScalar dRFunit dRinc dRFbase

end Geo

namespace Cell
open Geo

variable (X : Cell (SchFT K)) (i : ℤ)

def incD (p : ℤ) : (X.coh (dRF K p)).H i →ₗ[K] X.HD i :=
  (X.cohNat (dRinc K p)).HLinear (cohNat_linear (dRinc_linear _ _)) i

lemma incD_apply (p : ℤ) (x) : X.incD i p x = (X.cohNat (dRinc K p)).H i x := rfl

/-- Algebraic Hodge filtration. -/
def FD (p : ℤ) : Submodule K (X.HD i) :=
  LinearMap.range (X.incD i p)

lemma mem_FD (p : ℤ) (x) :
    x ∈ X.FD i p ↔ ∃ y, (X.cohNat (dRinc K p)).H i y = x := Iff.rfl

lemma antitone_FD : Antitone (X.FD i) := by
  rintro p q h _ ⟨x, rfl⟩
  refine ⟨(X.cohNat (dRle K h)).H i x, ?_⟩
  rw [incD_apply, incD_apply, ← dRinc_le _ h, cohNat_comp, Cx.Hom.comp_H]
  rfl

lemma FD_eq_top_of_qiso (h : (LogOpen K).Qiso) {p : ℤ} (hp : p ≤ 0) :
    X.FD i p = ⊤ :=
  LinearMap.range_eq_top.mpr
    (X.qiso_cohNat (fun _ => dRinc_qiso K h hp _) i).surjective

lemma FD_eq_bot_of_lt {p : ℤ} (h : ∀ a, i - X.deg a < p) :
    X.FD i p = ⊥ := by
  have : (X.coh (dRF K p)).IsGE (i+1) :=
    X.coh_isGE fun a j hj => dRF_isGE K p _ j (by specialize h a; omega)
  have := this.H i (by omega)
  apply bot_unique
  rintro _ ⟨x,rfl⟩
  rw [Subsingleton.elim x 0, map_zero]
  exact Submodule.zero_mem _

variable {X i} {p j d : ℤ} {Y : Cell (SchFT K)}

lemma pullD_mem_FD (f : X ⟶ Y) {y} (h : y ∈ Y.FD i p) :
    pullD i f y ∈ X.FD i p := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, (Cx.square_H_apply (cohNat_naturality (dRinc K p) f) x).symm⟩

lemma Along.pullD_incD {Z : Cell (SchFT L)} {σ : K →+* L} (f : Along Z X (Sp.map σ)) (x) :
    f.pullD i (X.incD i p x) = Z.incD i p ((f.pull (dRFbase σ p)).H i x) :=
  Cx.square_H_apply (f.pull_square (dRFbase σ p) (dRbase σ) (dRinc K p) (dRinc L p)
    (dRinc_base σ p)).symm x

lemma Along.pullD_mem_FD {Z : Cell (SchFT L)} {σ : K →+* L} (f : Along Z X (Sp.map σ))
    {x} (hx : x ∈ X.FD i p) : f.pullD i x ∈ Z.FD i p := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_, (f.pullD_incD y).symm⟩

lemma δD_mem_FD (f : X ⟶ Y) (h : i+1=j) {x} (hx : x ∈ X.FD i p) :
    δD f h x ∈ (cone f).FD j p := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_, (DFunLike.congr_fun ((coneLES_nat _ f (dRinc K p)).comm_δ h) y).symm⟩

private lemma mem_range_move {A B A' B' : Type*}
    {a : A → A'} {b : B → B'} {f : A → B} {f' : A' → B'}
    (ha : Function.Surjective a) (hb : Function.Injective b)
    (h : ∀ x, b (f x) = f' (a x)) (y : B) :
    (∃ x, f x = y) ↔ ∃ x, f' x = b y :=
  ⟨by rintro ⟨x,rfl⟩; exact ⟨_,(h x).symm⟩,
    by rintro ⟨x,hx⟩; obtain ⟨x,rfl⟩ := ha x; exact ⟨x,hb ((h x).trans hx)⟩⟩

lemma shiftD_mem_FD (h : d+j=i) (x) :
    X.shiftD h x ∈ X.FD j p ↔ x ∈ (X.shift d).FD i p :=
  (mem_range_move (X.HShift (dRF K p) h).surjective (X.shiftD h).injective
    (HShift_nat _ h (dRinc K p)) x).symm

lemma single_mem_FD (A : SchFT K) (x) :
    x ∈ (single A).FD i p ↔
      ∃ y, ((dRinc K p).app (op A)).H i y = singleD i A x :=
  mem_range_move (Cx.iso_qiso (cohSingleIso (dRF K p) A) i).surjective
    (singleD i A).injective (Cx.square_H_apply (cohSingleIso_nat _ (dRinc K p) A)) x

/-! ## Logarithmic forms -/
variable (A : Cell (SNC K))

abbrev snCell := A.map (SnPair.openF (Sp K))

local notation "oF" => SnPair.openF (Sp K)

def fromLog (i : ℤ) : (A.coh (Log K)).H i →ₗ[K] A.snCell.HD i :=
  (A.cohAlong oF (LogToD K)).HLinear (A.cohAlong_linear oF (LogToD_linear K)) i

lemma fromLog_apply (x) : A.fromLog i x = (A.cohAlong oF (LogToD K)).H i x := rfl

lemma fromLog_eq (x) :
    A.fromLog i x = A.snCell.fromN i ((A.cohAlong oF (LogOpen K)).H i x) := by
  rw [fromLog_apply, LogToD, restrictMap, ← cohAlong_post, Cx.Hom.comp_H]; rfl

lemma pullD_fromLog {A B : Cell (SNC K)} (f : A ⟶ B) (x) :
    pullD i (mapMap oF f) (B.fromLog i x) = A.fromLog i ((pull (Log K) f).H i x) :=
  Cx.square_H_apply (cohAlong_naturality oF (LogToD K) f) x

lemma fromLog_inc (x) :
    A.fromLog i ((A.cohNat (Loginc K p)).H i x) =
      A.snCell.incD i p ((A.cohAlong oF (dRFunit K p)).H i x) :=
  Cx.square_H_apply (show
    (A.cohAlong oF (LogToD K)).comp (A.cohNat (Loginc K p)) =
      (A.snCell.cohNat (dRinc K p)).comp (A.cohAlong oF (dRFunit K p)) from by
      rw [cohAlong_pre, ← dRinc_unit, restrictMap, ← cohAlong_post]) x

lemma fromLog_inc_mem_FD (x) :
    A.fromLog i ((A.cohNat (Loginc K p)).H i x) ∈ A.snCell.FD i p :=
  ⟨_, (A.fromLog_inc x).symm⟩

variable (i) (B : SNC K)

def singleFromLog : ((Log K).obj (op B)).H i →ₗ[K] (single B.U).HD i :=
  (singleD i B.U).symm.toLinearMap ∘ₗ
    ((LogToD K).snAt B).HLinear (LogToD_linear K _) i

lemma singleD_singleFromLog (x) :
    singleD i B.U (singleFromLog i B x) = ((LogToD K).snAt B).H i x :=
  (singleD ..).apply_symm_apply _

lemma singleFromLog_inc (x) :
    singleD i B.U (singleFromLog i B (((Loginc K p).app (op B)).H i x)) =
      ((dRinc K p).app (op B.U)).H i (((dRFunit K p).snAt B).H i x) := by
  rw [singleD_singleFromLog]
  exact Cx.square_H_apply
    (congrArg (fun f => Cx.NatX.app f (op B)) (dRinc_unit K p)).symm x

lemma singleFromLog_inc_mem_FD (x) :
    singleFromLog i B (((Loginc K p).app (op B)).H i x) ∈ (single B.U).FD i p :=
  (single_mem_FD ..).mpr ⟨_, (singleFromLog_inc i B x).symm⟩

lemma singleFromLog_eq (x) :
    singleD i B.U (singleFromLog i B x) =
      ((dRunit K).app (op B.U)).H i (((LogOpen K).snAt B).H i x) := by
  rw [singleD_singleFromLog, LogToD, Cx.NatX.snAt_comp, Cx.Hom.comp_H]; rfl

end Cell
end OAI.NumberTheory.Transcendence
