module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.EvalRead
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.API
import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.NFormsEff

/-!
# Effective evaluation on affine U

Given scheme data and semidecision of log membership of a global section
(in cases with injective prelog), compute on U of the global sections.
For a diagram of units-log spaces, effectively evaluate in ordinary
differential forms.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Effective Deep Deep.Period LogFam

namespace Evaluate

section
variable {I : Type} [SmallCategory I] {k : Type} [CommRing k]

class FiniteType (F : I ⥤ Families k) : Prop where
  sft (i : I) : IsSFT (F.obj i).π.hom

@[implicit_reducible]
def scheme (F : I ⥤ Families k) [FiniteType F] (i : I) : SchFT k :=
  @SFT.mk _ _ (F.obj i).π.hom (FiniteType.sft i)

class Plan (F : I ⥤ Families k) extends FiniteType F where
  display (i : I) : AGFrame (scheme F i)
  faithful (i : I) : Function.Injective (global F i).α

attribute [implicit_reducible, instance] Plan.display

variable (F : I ⥤ Families k) [Plan F]

def gamma (i : I) : Γ((scheme F i).X, ⊤) ≃+* (global F i).A :=
  (F.obj i).total.gamma

variable [ERep k]

instance (i) : ERep (global F i).A := .via (gamma F i).symm

instance (i) : ERep (global F i).M := .via (global F i).α

instance (i) (L) : ERep (carrier F L i) :=
  inferInstanceAs (ERep ((isValid F i).univ L))

def stage (i : I) : ETask :=
  schemeData (scheme F i) ∧ₑ (INPUT a, semi (a ∈ Set.range (global F i).α))

end

local macro "IDX " I:ident ", " t:term : term =>
  `(ALL ($I:ident : Type) [SmallCategory $I], $t)

local macro "FAM " I:ident ppSpace k:ident ppSpace F:ident ppSpace i:ident ", " t:term : term =>
  `(ALL ($F:ident : $I ⥤ Families $k) [Plan $F] ($i:ident : $I), $t)

@[effect] lemma eff_gamma :
    Can (IDX I, ERING k, FAM I k F i, getE (gamma F i)) := by
  eff_intro' I k F i
  eff_split
  · eff_intro a
    eff_change getE ((gamma F i).symm (gamma F i a))
    rw [RingEquiv.symm_apply_apply]
    eff
  · eff_intro (x,h)
    eff_apply h

private lemma enum_equiv :
    Can (ALL (R S : Type) [CommRing R] [CommRing S] [ERep R] [ERep S],
      enumRing R ⟶ₑ INPUT _ : R ≃+* S, enumRing S) := by
  eff_intro' R S e
  eff_split
  · repeat' first | eff_split | eff_intro _
    all_goals
      rw [← congrArg getE (RingEquiv.apply_symm_apply e _)]
      simp only [map_zero e.symm, map_one e.symm, map_add e.symm, map_mul e.symm, map_neg e.symm]
      eff
  eff_split
  · eff_intro x y
    rw [← e.symm.injective.eq_iff]
    eff
  · eff_apply can_enum_surj R S _ e.surjective
    all_goals eff

@[effect] lemma eff_ring [AG] :
    Can (IDX I, ERING k, FAM I k F i,
      schemeData (scheme F i) ⟶ₑ enumRing (global F i).A) := by
  eff_intro' I k F i +_
  eff_apply enum_equiv _ _ (gamma F i)
  all_goals eff

@[effect] lemma eff_alpha :
    Can (IDX I, ERING k, FAM I k F i,
      getE ⇑(global F i).α) := by
  eff_intro' I k F i (x,h)
  eff_apply h

lemma eff_pl [AG] :
    Can (IDX I, ERING k, FAM I k F i, stage F i ⟶ₑ plData (global F i)) := by
  eff_intro' I k F i +_
  eff_split
  · eff
  eff_split
  · eff_split
    · eff_change getE ((global F i).α 1)
      rw [map_one]
      eff
    · eff_intro x y
      eff_change getE ((global F i).α (x*y))
      rw [map_mul]
      eff
  eff_split
  · eff_intro x y
    rw [← (Plan.faithful (F := F) i).eq_iff]
    eff
  eff_split
  · let a := (global F i).α
    let e := Equiv.ofInjective a (Plan.faithful i)
    eff_apply can_enum_surj _ _ _ e.symm.surjective
    · unfold a
      eff
    · eff_intro x
      eff_change getE (a (e.symm x))
      rw [show a (e.symm x) = x.val from congrArg Subtype.val (e.apply_symm_apply x)]
      eff
  eff

@[effect] lemma eff_base [AG] :
    Can (IDX I, ERING k, FAM I k F i, stage F i ⟶ₑ getE (fun a : k => (base F i).ring a)) := by
  eff_intro' I k F i x
  rw [base_eq]
  eff_change getE (gamma F i (Sp.adj (scheme F i).π x))
  eff

lemma eff_carrier [AG] [EffectiveU] :
    Can (IDX I, ERING k, FAM I k F i, stage F i ⟶ₑ
      INPUT L, trayFrameData (carrier F L i)) := by
  eff_intro' I k F i L
  eff_apply EffectiveU.basicUniv k (global F i) (base F i) (isValid F i) L
  all_goals eff [eff_pl]

section
attribute [local irreducible] trayFrameData
attribute [effect] eff_carrier
end

section
variable {I : Type} [SmallCategory I] {k l : Type} [CommRing k] [CommRing l]
    (F : I ⥤ Families k) (G : I ⥤ Families l) (i j : I)

@[implicit_reducible]
def change (f : (G.obj j).total ⟶ (F.obj i).total) :
    (global F i).Hom (global G j) := f.globMap

private def transfer (u : k →+* l) (L : ℕ∞)
    (f : (G.obj j).total ⟶ (F.obj i).total)
    (e : (change F G i j f).comp (base F i) =
      (base G j).comp (Prelog.unitsMap u).bundle) :
    (carrier F L i).Hom (carrier G L j) :=
  (isValid F i).map (isValid G j) le_rfl (PDBase.basic_map u) (change F G i j f) e

end

local macro "CHANGE " I:ident ppSpace k:ident ppSpace l:ident
    ppSpace F:ident ppSpace G:ident ppSpace i:ident ppSpace j:ident
    ppSpace f:ident ", " t:term : term =>
  `(IDX $I, ERING $k $l, FAM $I $k $F $i, FAM $I $l $G $j,
    schemeData (scheme $F $i) ⟶ₑ schemeData (scheme $G $j) ⟶ₑ
    ALL $f:ident : (Functor.obj $G $j).total ⟶ (Functor.obj $F $i).total,
      fullMapData (scheme $G $j) (scheme $F $i) (LogSch.Hom.hom $f) ⟶ₑ $t)

private lemma eff_change_ring [AG] :
    Can (CHANGE I k l F G i j f,
      getE ⇑(change F G i j f).ring) := by
  eff_intro' I k l F i G j f x
  eff_rep
  let g : (scheme G j).X ⟶ (scheme F i).X := f.hom
  eff_via (g.appTop ((gamma F i).symm x))
  · eff
  · exact (LogSch.glob_natural_symm f x).symm

private lemma eff_transfer [AG] :
    Can (CHANGE I k l F G i j f, INPUT u, ALL L e,
      getE ⇑(transfer F G i j u L f e).f) := by
  eff_intro' I k l F i G j f u L e
  eff_apply EffectiveU.basicUnivMap
    k (global F i) _ (isValid F i) l (global G j) _ (isValid G j)
    L L le_rfl _ (PDBase.basic_map u) (change F G i j f) e
  · eff_change getE ⇑u
    eff
  · eff [eff_change_ring]
  · eff_intro x
    eff_change getE ((global G j).α ((change F G i j f).map x))
    rw [PLRing.Hom.comm]
    eff [eff_change_ring]

open scoped EffectiveU

lemma eff_move [AG] :
    Can (IDX I, ERING k, FAM I k F i, ALL (j : I) (f : i ⟶ j),
      schemeData (scheme F i) ⟶ₑ schemeData (scheme F j) ⟶ₑ
      fullMapData (scheme F i) (scheme F j) (F.map f).hom.hom ⟶ₑ
      ALL L p, getE ((move F i L f).fil p)) := by
  eff_intro' I k F i j f L p
  eff_apply EffectiveU.filMap _ _ p _
  eff_apply eff_transfer I k k F j F i (F.map f).hom (.id _) L (AffineU.move_sq F f)
  all_goals eff

lemma eff_pull [AG] :
    Can (IDX I, ERING k l, FAM I k F i, ALL (G : I ⥤ Families l) [Plan G],
      INPUT (u : k →+* l), ALL (m : DMap G F (LogSch.unitsMap (Sp.map u))),
      schemeData (scheme F i) ⟶ₑ schemeData (scheme G i) ⟶ₑ
      fullMapData (scheme G i) (scheme F i) (m.app i).hom.hom ⟶ₑ
      ALL L, getE (pull F i G L u m).cx) := by
  eff_intro' I k l F i G u m L
  eff_apply EffectiveU.cxMap _ _ _
  eff_apply eff_transfer I k l F i G i (m.app i).hom u L (AffineU.pullTray_sq u m i)
  all_goals eff

section
variable {I : Type} [SmallCategory I] {k : Type} [CommRing k] (X : I ⥤ SchFT k)

instance [d : ∀ i, AGFrame (X.obj i)] : Plan (opens X) where
  sft i := (X.obj i).sft
  display := d
  faithful i := ((opens X).obj i).total.glob_inj (LogSch.units_injective _)

lemma opens_range (i : I) (a) :
    a ∈ Set.range (global (opens X) i).α ↔ IsUnit a :=
  LogSch.mem_units_glob (X.obj i).X _

end

lemma eff_output [AG] [EffectiveU] [UWords] :
    Can (IDX I, ERING k, ALL (X : I ⥤ SchFT k) [∀ i, AGFrame (X.obj i)] (i : I),
      schemeData (X.obj i) ⟶ₑ INPUT (L : ℕ∞), ALL g ga, getE (@output _ _ _ _ L i X g ga)) := by
  eff_intro' I k X i +d L g ga n x
  eff_have : stage (opens X) i
  · eff_split
    · eff_apply d
    eff_change schemeData (scheme (opens X) i) at d
    eff_intro a
    rw [opens_range, isUnit_iff_exists_inv]
    eff
  eff_obtain l hl := EffectiveU.basicWords k (global (opens X) i) _ (isValid (opens X) i)
    (fun m => (opens_range X i _).mp ⟨m,rfl⟩) L n x.val x.property
  all_goals try eff [eff_pl]
  rw [output_eq i X g ga x hl.2 hl.1]
  eff_apply NForms.can_mk
  eff_change getE (l.subst (gamma (opens X) i).symm)
  eff

end Evaluate
end OAI.NumberTheory.Transcendence.IntegralSearch
