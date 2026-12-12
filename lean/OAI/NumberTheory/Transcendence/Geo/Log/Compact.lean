module

public import OAI.NumberTheory.Transcendence.Geo.Log.SnPair
public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Geo.Log.Eval

/-!
# Log de Rham complexes for compactifications

* `logs`: presheaf on good pairs, for any theory.
* Compatibility with base change.
* `logsOpen`: to the naïve theory on the open.
* `Log`, `LogF`, `NF`: derived sections of all, and cutoffs;
  maps, bounds.

For performance consider

    open OAI.NumberTheory.Transcendence DiffSpace
    attribute [local irreducible]
      derived sections into
      derivedF sectionsF incF leF intoF incΓF leΓF
      LogFam.space LogFam.Map.space LogFam.spaceScalar
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open LogFam LogSch DiffSpace

attribute [local irreducible]
  derived sections into
  derivedF sectionsF incF leF intoF incΓF leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
attribute [local implicit_reducible] SFT.baseChangeFunctor SnPair.baseChangeFunctor SnPair.openF SnPair.barF
attribute [local instance] Cx.ScalarF.comp'

lemma LogFam.Map.isIso_eval (F : Theory) {S : LogSch} {A B : LogFam S} (f : A ⟶ B) [IsIso f] :
    IsIso (show B.evalObj F ⟶ A.evalObj F from f.eval F) :=
  inferInstanceAs (IsIso ((LogFam.eval F (𝟭 (LogFam S))).map f.op))

namespace Geo

variable (F : Theory)
variable {K L M : Type} [CommRing K] [CommRing L] [CommRing M]

@[implicit_reducible]
def logs (F : Theory) (K : Type) [CommRing K] : (SNC K)ᵒᵖ ⥤ Cx :=
  LogFam.eval F (SnPair.log (Sp K))

instance : Cx.ScalarF K (logs F K) :=
  evalScalar F _ (spScalars K)

/-! ## Base change -/

def logsBase (σ : K →+* L) :
    Cx.NatX (logs F K) ((SnPair.baseChangeFunctor (Sp.map σ)).op ⋙ logs F L) :=
  (SnPair.logBase (Sp.map σ)).eval F

lemma logsBase_semi (σ : K →+* L) : (logsBase F σ).Semilinear σ :=
  (SnPair.logBase (Sp.map σ)).eval_semi F σ (unitsMap_mapSec σ)

abbrev logsRingIdIso (X : SNC K) :
    X.baseChange (Sp.map (RingHom.id K)) ≅ X :=
  (X.cart _).iso ((SnPair.Cart.id X).cast Sp.map_id.symm)

lemma logsBase_id (X : SNC K) :
    (logsBase F (RingHom.id K)).app (op X) = (logs F K).map (logsRingIdIso X).hom.op :=
  Map.eval_congr F (f := (X.cart _).log) (g := (logsRingIdIso X).hom.log)
    (fromDivisorial_ext (by
      change (X.bar.cart _).hom = (naiveRingIdIso X.bar).hom.hom
      simpa using! ((X.bar.cart _).iso_hom
        ((SFT.Cart.id X.bar).cast Sp.map_id.symm)).symm))

lemma logsBase_comp (σ : K →+* L) (τ : L →+* M) (X : SNC K) :
    ((logsBase F τ).app (op (X.baseChange (Sp.map σ)))).comp ((logsBase F σ).app (op X)) =
      ((logs F M).map (X.baseChangeCompIso _ _ _ (Sp.map_comp τ σ).symm).hom.op).comp
        ((logsBase F (τ.comp σ)).app (op X)) := by
  refine (Map.eval_comp F ((X.baseChange _).cart (Sp.map τ)).log
    (X.cart (Sp.map σ)).log).symm.trans ?_
  refine Eq.trans ?_ (Map.eval_comp F
    (X.baseChangeCompIso _ _ _ (Sp.map_comp τ σ).symm).hom.log (X.cart _).log)
  exact Map.eval_congr F (fromDivisorial_ext
    (SFT.baseChangeCompIso_hom (G := X.bar) _ _ _ (Sp.map_comp τ σ).symm).symm)

/-! ## Restriction to the open -/

def logsOpen (F : Theory) (K : Type) [CommRing K] :
    Cx.NatX (logs F K) ((SnPair.openF (Sp K)).op ⋙ naive F K) :=
  (DMap.ofHom (SnPair.logJNat (Sp K))).eval F

lemma logsOpen_linear : (logsOpen F K).Linear K :=
  (DMap.ofHom (SnPair.logJNat (Sp K))).eval_linear F (spScalars K)

lemma logsOpen_qiso_of_isIso (X : SNC K) [IsIso X.j] :
    ((logsOpen F K).app (op X)).Qiso := by
  have := Map.isIso_eval F X.logJ
  exact Cx.iso_qiso (asIso (X.logJ.eval F))

lemma logsOpen_base (σ : K →+* L) (X : SNC K) :
    ((naiveBase F σ).app (op X.U)).comp ((logsOpen F K).app (op X)) =
      ((logsOpen F L).app (op (X.baseChange (Sp.map σ)))).comp
        ((logsBase F σ).app (op X)) := by
  refine (Map.eval_comp F ((naiveCart σ).app X.U) X.logJ).symm.trans ?_
  refine Eq.trans ?_ (Map.eval_comp F (X.baseChange (Sp.map σ)).logJ
    (X.cart (Sp.map σ)).log)
  exact Map.eval_congr F (fromUnits_ext (X.cart (Sp.map σ)).comm.eq.symm)

/-! ## From the compactification -/

def logsBar (F : Theory) (K : Type) [CommRing K] :
    Cx.NatX ((SnPair.barF (Sp K)).op ⋙ naive F K) (logs F K) :=
  (DMap.ofHom (SnPair.logForgetNat (Sp K))).eval F

lemma logsBar_linear : (logsBar F K).Linear K :=
  (DMap.ofHom (SnPair.logForgetNat (Sp K))).eval_linear F (spScalars K)

lemma logsBar_base (σ : K →+* L) (X : SNC K) :
    ((logsBase F σ).app (op X)).comp ((logsBar F K).app (op X)) =
      ((logsBar F L).app (op (X.baseChange (Sp.map σ)))).comp
        ((naiveBase F σ).app (op X.bar)) := by
  refine (Map.eval_comp F (X.cart (Sp.map σ)).log X.logForget).symm.trans ?_
  refine Eq.trans ?_ (Map.eval_comp F (X.baseChange (Sp.map σ)).logForget
    ((naiveCart σ).app X.bar))
  exact Map.eval_congr F (toUnits_ext
    ((Category.comp_id (X.bar.cart (Sp.map σ)).hom).trans (Category.id_comp _).symm))

lemma logsOpen_bar (X : SNC K) :
    ((logsOpen F K).app (op X)).comp ((logsBar F K).app (op X)) =
      (naive F K).map X.j.op :=
  (Map.eval_comp F X.logJ X.logForget).symm.trans
    (Map.eval_congr F (g := (ofSFT _).map X.j) (congrArg Map.hom X.logJ_logForget))

/-! ## Theory maps -/

variable {F G : Theory} (w : TheoryMap F G)

def logsMap (w : TheoryMap F G) (K : Type) [CommRing K] :
    Cx.NatX (logs F K) (logs G K) :=
  evalMap w (SnPair.log (Sp K))

lemma logsMap_linear : (logsMap w K).Linear K :=
  evalMap_linear w (SnPair.log (Sp K)) (spScalars K)

lemma logsMap_base (σ : K →+* L) :
    (logsBase G σ).comp (logsMap w K) =
      ((logsMap w L).whisker (SnPair.baseChangeFunctor (Sp.map σ)).op).comp (logsBase F σ) :=
  (SnPair.logBase (Sp.map σ)).eval_nat w

lemma logsMap_open :
    (logsOpen G K).comp (logsMap w K) =
      ((naiveMap w K).whisker (SnPair.openF _).op).comp (logsOpen F K) :=
  (DMap.ofHom (SnPair.logJNat (Sp K))).eval_nat w

lemma logsMap_bar :
    (logsBar G K).comp ((naiveMap w K).whisker (SnPair.barF _).op) =
      (logsMap w K).comp (logsBar F K) :=
  (DMap.ofHom (SnPair.logForgetNat (Sp K))).eval_nat w

lemma logsMap_comp {H : Theory} (v : TheoryMap G H) :
    logsMap (v.comp w) K = (logsMap v K).comp (logsMap w K) := rfl

lemma naiveMap_comp {H : Theory} (v : TheoryMap G H) :
    naiveMap (v.comp w) K = (naiveMap v K).comp (naiveMap w K) := rfl

/-! ## Particular theories -/

/-- Derived global sections of logarithmic forms. -/
abbrev Log (K : Type) [CommRing K] := logs derived K

/-- Global logarithmic forms. -/
abbrev LogΓ (K : Type) [CommRing K] := logs sections K

abbrev LogBase (σ : K →+* L) := logsBase derived σ

abbrev LogOpen (K : Type) [CommRing K] :
    Cx.NatX (Log K) ((SnPair.openF (Sp K)).op ⋙ N K) :=
  logsOpen derived K

lemma LogOpen_linear : (LogOpen K).Linear K := logsOpen_linear _

abbrev Loginto (K : Type) [CommRing K] : Cx.NatX (LogΓ K) (Log K) :=
  logsMap into K

abbrev LogF (K : Type) [CommRing K] (p : ℤ) := logs (derivedF p) K

abbrev Loginc (K : Type) [CommRing K] (p : ℤ) :
    Cx.NatX (LogF K p) (Log K) :=
  logsMap (incF p) K

abbrev Logle (K : Type) [CommRing K] {p q : ℤ} (h : p ≤ q) :
    Cx.NatX (LogF K q) (LogF K p) :=
  logsMap (leF h) K

lemma Loginc_linear (p : ℤ) : (Loginc K p).Linear K := logsMap_linear (incF p)

lemma Loginc_le {p q : ℤ} (h : p ≤ q) :
    (Loginc K p).comp (Logle K h) = Loginc K q :=
  congrArg (fun u => logsMap u K) (incF_leF h)

lemma Log_isGE (X : (SNC K)ᵒᵖ) : ((Log K).obj X).IsGE 0 :=
  derived_isGE (X.unop.family.space)

lemma LogF_isGE (p : ℤ) (X : (SNC K)ᵒᵖ) : ((LogF K p).obj X).IsGE p :=
  derivedF_isGE (X.unop.family.space) p

lemma Loginc_qiso {p : ℤ} (h : p ≤ 0) (X : (SNC K)ᵒᵖ) :
    ((Loginc K p).app X).Qiso :=
  incF_qiso (X.unop.family.space) h

abbrev NF (K : Type) [CommRing K] (p : ℤ) := naive (derivedF p) K

abbrev Ninc (K : Type) [CommRing K] (p : ℤ) :
    Cx.NatX (NF K p) (N K) :=
  naiveMap (incF p) K

abbrev Nle (K : Type) [CommRing K] {p q : ℤ} (h : p ≤ q) :
    Cx.NatX (NF K q) (NF K p) :=
  naiveMap (leF h) K

lemma Ninc_linear (p : ℤ) : (Ninc K p).Linear K := naiveMap_linear (incF p)

lemma Ninc_le {p q : ℤ} (h : p ≤ q) :
    (Ninc K p).comp (Nle K h) = Ninc K q :=
  congrArg (fun u => naiveMap u K) (incF_leF h)

lemma N_isGE (X : (SchFT K)ᵒᵖ) : ((N K).obj X).IsGE 0 :=
  derived_isGE ((naiveSpaces K).obj X.unop)

lemma NF_isGE (p : ℤ) (X : (SchFT K)ᵒᵖ) : ((NF K p).obj X).IsGE p :=
  derivedF_isGE ((naiveSpaces K).obj X.unop) p

lemma Ninc_qiso {p : ℤ} (h : p ≤ 0) (X : (SchFT K)ᵒᵖ) :
    ((Ninc K p).app X).Qiso :=
  incF_qiso ((naiveSpaces K).obj X.unop) h

lemma Log_eq (K : Type) [CommRing K] :
    Log K = DR (SnPair.log (Sp K)) := rfl

lemma Log_scalar (K : Type) [CommRing K] :
    (inferInstance : Cx.ScalarF K (Log K)) = drScalar (SnPair.log (Sp K)) (spScalars K) := rfl

lemma LogF_eq (K : Type) [CommRing K] (p : ℤ) :
    LogF K p = DRF (SnPair.log (Sp K)) p := rfl

lemma Loginc_eq (K : Type) [CommRing K] (p : ℤ) :
    Loginc K p = drInc (SnPair.log (Sp K)) p := rfl

end Geo
end OAI.NumberTheory.Transcendence
