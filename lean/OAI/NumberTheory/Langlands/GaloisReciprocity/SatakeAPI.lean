module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Satake
public import OAI.NumberTheory.Langlands.Param.Weight
public import OAI.NumberTheory.Langlands.FRep.Weights
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.GeoTate
public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs
public import OAI.NumberTheory.Langlands.MotionArc.Arc
public import OAI.NumberTheory.Langlands.Param.IndDefs
public import OAI.NumberTheory.Langlands.FRep.OpenKer
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Operations for Satake matching
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}

namespace Satake

open Extensions

lemma dim (h : Satake ι X P) : P.dim = X.dim := by
  obtain ⟨v,hv⟩ := Eventually.exists h
  simpa [Param.gFrobRoots,FRep.gFrobRoots] using congrArg Multiset.card hv

variable (K e ι) in
lemma zero : Satake ι 0 (0 : Param (ZF K e)) :=
  Eventually.of_forall fun _ => by simp [Param.gFrobRoots,FRep.gFrobRoots]

variable (K e ι) in
lemma one : Satake ι 1 (1 : Param (ZF K e)) :=
  Eventually.of_forall fun _ => by simp [Param.gFrobRoots,FRep.gFrobRoots]

lemma of_char (h : Satake ι X P) (hY : Y.char = X.char) : Satake ι Y P := by
  unfold Satake FRep.gFrobRoots
  rw [FRep.roots_eq_of_char_eq hY]
  exact h

lemma of_iso (h : Satake ι X P) (hY : Y.Iso X) : Satake ι Y P :=
  h.of_char hY.char

lemma prod (hX : Satake ι X P) (hY : Satake ι Y Q) :
    Satake ι (X.prod Y) (P + Q) := by
  unfold Satake Param.gFrobRoots FRep.gFrobRoots at *
  filter_upwards [hX,hY] with v hv hv'
  rw [Param.roots_add,FRep.roots_prod,hv,hv',Multiset.map_add]

lemma tensor (hX : Satake ι X P) (hY : Satake ι Y Q) :
    Satake ι (X.tensor Y) (P * Q) := by
  unfold Satake Param.gFrobRoots FRep.gFrobRoots at *
  filter_upwards [hX,hY] with v hv hv'
  rw [Param.roots_mul,FRep.roots_tensor,hv,hv',Multiset.map_tensor _ _ _ (map_mul ι)]

private lemma map_inv (s : Multiset (QpBar p)) :
    (s.map ι).map (·⁻¹) = (s.map (·⁻¹)).map ι := by
  simp

lemma dual (h : Satake ι X P) : Satake ι X.dual P.dual := by
  unfold Satake Param.gFrobRoots FRep.gFrobRoots at *
  filter_upwards [h] with v hv
  rw [Param.roots_dual,FRep.roots_dual,hv,map_inv]

lemma arithmetic (h : Satake ι X P) : ∀ᶠ v : FinPlace F in cofinite,
    P.roots (aFrob K e v) = (X.aFrobRoots v).map ι := by
  simpa only [Satake,Param.gFrobRoots,FRep.gFrobRoots,Param.roots_dual_eq,FRep.roots_dual_eq,
    gFrob,FinPlace.gFrob_eq, inv_inv] using! h.dual

lemma of_arithmetic (h : ∀ᶠ v : FinPlace F in cofinite,
    P.roots (aFrob K e v) = (X.aFrobRoots v).map ι) : Satake ι X P := by
  unfold Satake
  filter_upwards [h] with v hv
  rw [Param.gFrobRoots,FRep.gFrobRoots,gFrob,FinPlace.gFrob_eq,
    Param.roots_inv,FRep.roots_inv,hv,map_inv,FRep.aFrobRoots]

lemma trace (h : Satake ι X P) : ∀ᶠ v : FinPlace F in cofinite,
    P.char (gFrob K e v) = ι (X.gFrobTrace v) := by
  filter_upwards [h] with v hv
  rw [← Param.sum_roots,FRep.gFrobTrace, ← FRep.sum_roots,map_multiset_sum]
  exact congrArg Multiset.sum hv

lemma trace_arithmetic (h : Satake ι X P) : ∀ᶠ v : FinPlace F in cofinite,
    P.char (aFrob K e v) = ι (X.aFrobTrace v) := by
  filter_upwards [h.arithmetic] with v hv
  rw [← Param.sum_roots,FRep.aFrobTrace, ← FRep.sum_roots,map_multiset_sum]
  exact congrArg Multiset.sum hv

end Satake

variable (K e ι)

/-- Compatibility properties for matches, stated at one comparison
for convenience. `SatakeAPI` assumes these jointly. -/
class SatakeRules : Prop where
  right_unique {X : _} {P Q : Param (ZF K e)} :
    Satake ι X P → Satake ι X Q → P = Q
  char_eq {X Y : _} {P : Param (ZF K e)} :
    Satake ι X P → Satake ι Y P → X.IsContinuous → Y.IsContinuous → X.char = Y.char
  hasWeight_iff {X : _} {P : Param (ZF K e)} :
    Satake ι X P → ∀ w, P.HasWeight w ↔ X.HasWeight ι w
  tate {X : _} {P : Param (ZF K e)} :
    Satake ι X P → ∀ n, Satake ι (X.tate n) (P.twist n)

  res {X : _} {P : Param (ZF K e)} :
    Satake ι X P → X.FinitelyRamified →
    ∀ {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E} (a : MotionArc K e e'),
    Satake ι (X.galRes a.f) (P.comp a.map)
  ind {X : _} {P : Param (ZF K e)} :
    Satake ι X P → X.FinitelyRamified →
    ∀ {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E} (a : MotionArc K e' e),
    Satake ι (X.galInd a.f) (P.ind a.map)
  artin_spec {X : FRep (QpBar p) (AbsGal F)} :
    X.OpenKer → Satake ι X (aut K e ι X) ∧
      ∀ g, (aut K e ι X).char g = ι (X.char (ZF.gal K e g))

class SatakeAPI : Prop where
  rules : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ), SatakeRules K e ι

attribute [instance] SatakeAPI.rules

variable {K e ι}

namespace Satake
export SatakeRules (right_unique char_eq hasWeight_iff tate res ind)

lemma aut_eq [SatakeAPI K] (h : Satake ι X P) : aut K e ι X = P :=
  right_unique (satake_aut ⟨P,h⟩) h

lemma left_unique [SatakeAPI K] (h : Satake ι X P) (h' : Satake ι Y P)
    (hc : X.IsContinuous) (hc' : Y.IsContinuous)
    (hs : X.Semisimple) (hs' : Y.Semisimple) :
    X.Iso Y :=
  (hs.iso_iff_char_eq hs').mpr (h.char_eq h' hc hc')
end Satake

variable (K e ι) [SatakeAPI K]

lemma satake_artin (h : X.OpenKer) : Satake ι X (aut K e ι X) :=
  (SatakeRules.artin_spec h).1

lemma aut_artin (h : X.OpenKer) (g) :
    (aut K e ι X).char g = ι (X.char (ZF.gal K e g)) :=
  (SatakeRules.artin_spec h).2 g

end OAI.NumberTheory.Langlands.GaloisReciprocity
