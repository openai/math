module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftFactors
public import OAI.NumberTheory.Langlands.Lines
public import OAI.NumberTheory.Langlands.GeomAPI

import OAI.NumberTheory.Langlands.Param.TimeUnitary
import OAI.NumberTheory.Langlands.Param.TimeTrivialBasic
import OAI.NumberTheory.Langlands.Param.Factors
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.Param.FactorTwist
import OAI.NumberTheory.Langlands.FRep.Exterior
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FRep.GeoFactors

/-!
# Completing the lifting rules

Time triviality for the lift (after normalization) uses the rank-one
comparison for the determinant of each constituent.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}

lemma Satake.det (h : Satake ι X P) :
    Satake ι (FRep.line X.det) (Param.lineUnit P.detUnit) := by
  filter_upwards [h] with v hv
  rw [Param.gFrobRoots,FRep.gFrobRoots] at hv ⊢
  rw [Param.roots_lineUnit,FRep.roots_line,Multiset.map_singleton, Param.coe_detUnit,
    ← Param.prod_roots, hv, ← map_multiset_prod, FRep.prod_roots]

variable [PeriodRings] [GeoAPI] [SatakeAPI K] [Lines K] [TimeAPI K]

lemma time_simple (ha : AutImage ι P) (hs : P.Simple)
    {w : ℤ} (hw : P.HasWeight w) :
    (P.twist ((w:ℂ)/2)).TimeTrivial := by
  obtain ⟨X,hx,h⟩ := ha
  let R := Param.lineUnit P.detUnit
  let z := (P.dim : ℤ) * w
  let N := P.twist ((w:ℂ)/2)
  have he : R.twist ((z:ℂ)/2) = Param.lineUnit N.detUnit := by
    apply Param.ext; funext g
    rw [Param.char_twist,show R = Param.lineUnit _ from rfl,Param.char_lineUnit,
      Param.char_lineUnit,Param.coe_detUnit,Param.coe_detUnit,
      show N = P.twist _ from rfl, Param.det_twist, ← Complex.exp_nat_mul]
    dsimp only [z]; push_cast; ring_nf
  have hu : R.HasWeight z := by
    let g : ZF K e := (.ofAdd 1,1)
    rw [Param.HasWeight,he,Param.unitary_iff _ g (show (1:ℝ) ≠ 0 from one_ne_zero),
      Param.roots_lineUnit,Param.coe_detUnit]
    simpa only [Multiset.mem_singleton, forall_eq] using
      (show N.Unitary from hw).norm_det g
  have lm : LineMatch ι (FRep.line X.det) R z := by
    rw [show R = _ from h.det.aut_eq.symm]
    exact Lines.of_line e (FRep.dim_line _) hx.det ((h.det.hasWeight_iff _).mp hu)
  have ht := lm.hasRadial.timeTrivial
  rw [he] at ht
  have hs' : N.Simple := (P.simple_twist _).mpr hs
  refine hs'.timeTrivial_iff.mpr fun t => ?_
  have h' := ht t 1
  simpa [show ((1,1) : ZF K e) = 1 from rfl] using h'

lemma time_liftable (h : Liftable K e ι X) {w : ℤ} (hw : X.HasWeight ι w)
    (hle : P ≤ aut K e ι X) : (P.twist ((w:ℂ)/2)).TimeTrivial := by
  induction P using Param.simple_induction with
  | zero => simp
  | simple P hs =>
    apply time_simple (lift_select h hle) hs
    exact Param.Unitary.of_le ((h.satake_of_factors.hasWeight_iff w).mpr hw)
      ((Param.twist_le_twist ..).mpr hle)
  | add _ _ ih jh =>
    simpa using (ih (le_self_add.trans hle)).add (jh (le_add_self.trans hle))

variable [IndGeomAPI]

private theorem liftRules : LiftRules K e ι where
  satake := Liftable.satake_of_factors
  simple_iff := Liftable.simple
  timeTrivial h _ hw := time_liftable h hw le_rfl
  homDim := Liftable.isometry
  select h _ := lift_select h
  semisimple := by
    rintro _ ⟨X,hx,h⟩
    exact ⟨_,hx.ss,X.semisimple_ss,h.of_char X.char_ss⟩
  zero := ⟨_,FRep.geometric_zero,Satake.zero K e ι⟩
  one := ⟨_,FRep.geometric_one,Satake.one K e ι⟩
  add := by
    rintro _ _ ⟨X,hx,h⟩ ⟨Y,hy,g⟩
    exact ⟨_,hx.prod hy,h.prod g⟩
  mul := by
    rintro _ _ ⟨X,hx,h⟩ ⟨Y,hy,g⟩
    exact ⟨_,hx.tensor hy,h.tensor g⟩
  dual := by
    rintro _ ⟨X,hx,h⟩
    exact ⟨_,hx.dual,h.dual⟩
  twist := by
    rintro _ ⟨X,hx,h⟩ n
    exact ⟨_,hx.tate _,h.tate n⟩
  res := by
    rintro _ ⟨X,hx,h⟩ _ _ _ _ a
    exact ⟨_,hx.galRes _,h.res hx.finitelyRamified a⟩
  ind := by
    rintro _ ⟨X,hx,h⟩ _ _ _ _ a
    exact ⟨_,hx.galInd _,h.ind hx.finitelyRamified a⟩

theorem liftRulesAPI : LiftAPI K where
  rules _ _ _ _ := liftRules

end OAI.NumberTheory.Langlands.GaloisReciprocity
