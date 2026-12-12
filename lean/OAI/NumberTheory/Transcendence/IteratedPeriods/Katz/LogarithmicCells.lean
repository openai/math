module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.Pullback
public import OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts.Forms
import OAI.NumberTheory.Transcendence.Deep.Frob.Ncf

/-!
# Logarithmic Katz operators on cells with simple normal crossings

We prove compatibility with restriction to the interior and with smooth base change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Katz
open CategoryTheory Cell

/-! ## Cell bookkeeping -/

section
variable {J : Type} [SmallCategory J]
  {C D : Type 1} [Category.{0} C] [Category.{0} D]
  (W : Cell J) (F : J ⥤ C) (G : C ⥤ D)

private lemma strict_aux {ι : Type} [Fintype ι] {X : ι → D} {r d d' a b c e}
    (h : d = d')
    (i : Cell.mk ι r X d a b ≅ Cell.mk ι r X d' c e)
    (hi : i.hom.f = ZArrow.delta X) : ∃ h, i = eqToIso h := by
  cases h; exact ⟨rfl, Iso.ext (Cell.Hom.ext (congrFun₂ hi))⟩

lemma strict : ∃ h, W.mapCompIso F G = eqToIso h := by
  refine strict_aux ?_ (W.mapCompIso F G) rfl
  funext j k
  simp

lemma splice : (W.map F).map G = W.map (F ⋙ G) :=
  (strict W F G).choose.symm

open Cx
variable (P : Cᵒᵖ ⥤ Cx.{0}) (Q : Dᵒᵖ ⥤ Cx.{0})
  (a : NatX P (G.op ⋙ Q))

/-- Equality transport. -/
def shift {X Y : Cell D} (e : X = Y) (d : ℤ) :
    (X.coh Q).H d → (Y.coh Q).H d :=
  e ▸ id

lemma shift_eq {X Y : Cell D} (e : X = Y) (d x) :
    shift Q e d x = (Cell.pull Q (eqToHom e.symm)).H d x := by
  cases e
  rw [eqToHom_refl, Cell.pull_id]
  simp [shift]

lemma h_splice (d x) :
    (W.cohMapIso (F ⋙ G) Q).hom.H d
      (shift Q (splice W F G) d (((W.map F).cohAlong G a).H d x)) =
      (W.cohNat (a.whisker F.op)).H d ((W.cohMapIso F P).hom.H d x) := by
  have eq : eqToHom (splice W F G).symm = (W.mapCompIso F G).hom :=
    congrArg Iso.hom (strict W F G).choose_spec.symm
  rw [shift_eq, eq, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
  apply square_H_apply _ x
  ext; simp

end

namespace Log

open AlgebraicGeometry OAI.NumberTheory.Transcendence.PeriodRelations Marked Marked.LogRecipe Geo
open OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber LogSch LogFam

variable {A J : Type} [CommRing A] [SmallCategory J]
  (W : Cell J) (F : J ⥤ SNC A)

abbrev compact := F ⋙ SnPair.log (Sp A)
abbrev interior := F ⋙ SnPair.openF (Sp A)

lemma transverse [IsRegularRing A] (a : Axis A) :
    Transverse (compact F) a.proj a.dt := by
  constructor
  · intro x z
    obtain ⟨b,hb⟩ := a.dt_basis x
    exact ⟨_, by simpa [hb] using b.sum_repr z⟩
  · intro j x
    have h := (LogCharts.boundary (F.obj j)).hasCoord
    have g : a.proj.HasCoord := .units _
      (Scheme.Hom.smooth_iff_forall_smoothAt.mpr (fun y => (a.chart y).smoothAt))
    refine (h.stalk x).lift_value (g.stalk _) (LogSch.Hom.comp_stalkMap _ a.proj x)
      (g.cancel _) (h.cancel x) (((compact F).obj j).allows_base a.proj x)
      (x := a.dt _ ()) ?_
    obtain ⟨b,hb⟩ := a.dt_basis _
    exact ⟨b.coord (), by rw [← hb]; exact b.repr_self_apply () ()⟩

local instance : Cx.ScalarF A (DR (compact F)) :=
  drScalar _ (spScalars A)

def map (d) : LogCharts.LH (W.map F) d ≃ₗ[A] hcell (compact F) W d :=
  W.HMapEquiv F (Geo.Log A) A d

def op (a : Axis A) (d) : AddMonoid.End (LogCharts.LH (W.map F) d) :=
  Adelic.GaussManin.pullOp (map W F d) (katz (compact F) a.proj a.dt W d)

lemma op_eq (a : Axis A) (d x) :
    map W F d (op W F a d x) = katz (compact F) a.proj a.dt W d (map W F d x) :=
  Adelic.GaussManin.map_pullOp ..

def opening : DMap (interior F ⋙ ofSFT _) (compact F) (𝟙 _) :=
  (DMap.ofHom (SnPair.logJNat _)).whisker F

def openClass (d) (x : LogCharts.LH (W.map F) d) : (W.map (interior F)).HN d :=
  shift (N A) (splice W F (SnPair.openF _)) d (restrictClass (W.map F) x)

section
attribute [local irreducible] Cell.coh Cell.cohNat Cx.Hom.H
  DiffSpace.derived LogFam.space LogFam.Map.space LogFam.spaceScalar

lemma map_open (d x) :
    W.mapN (interior F) d (openClass W F d x) =
      (opening F).hcell W d (map W F d x) :=
  h_splice W F (SnPair.openF _) (Geo.Log A) (N A) (LogOpen A) d x

lemma interior_sm (j) : Smooth ((interior F).obj j).π :=
  inferInstanceAs (Smooth (F.obj j).U.π)

lemma restrict_op [IsRegularRing A] (a : Axis A) (d x) :
    a.op W (interior F) d (openClass W F d x) =
      openClass W F d (op W F a d x) := by
  apply (W.mapN (interior F) d).injective
  rw [Axis.op_eq,map_open,map_open,op_eq]
  refine DMap.katz_hcell _ (v := 𝟙 _) (by simp) ?_
    (transverse F a) (a.transv (interior_sm F)) _
  rw [Axis.dt, DiffSh.Allows.sections_dx]
  congr 1
  exact DFunLike.congr_fun (LogSch.id_mapSec (units (Sp A))) _

variable {B : Type} [CommRing B] (u : A →+* B)

abbrev upstairs := F ⋙ SnPair.baseChangeFunctor (Sp.map u)

def descent : DMap (compact (upstairs F u)) (compact F) (unitsMap (Sp.map u)) :=
  (SnPair.logBase _).whisker F

def pullClass (d) (x : LogCharts.LH (W.map F) d) :
    LogCharts.LH (W.map (upstairs F u)) d :=
  shift (Geo.Log B) (splice W F _) d ((LogRecipe.base (W.map F) u).H d x)

lemma map_pull (d x) :
    map W (upstairs F u) d (pullClass W F u d x) =
      (descent F u).hcell W d (map W F d x) :=
  h_splice W F _ (Geo.Log A) (Geo.Log B) (LogBase u) d x

variable [IsRegularRing A] [IsRegularRing B]
variable {E K : Type} [CommRing E] [CommRing K] [Algebra E A] [Algebra K B]
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {t : ι → A} {s : κ → B} {a : ι → Axis A} {b : κ → Axis B}

open KaehlerDifferential Module

/-- Base change, log Katz operators. -/
theorem op_base_change
    (h : OAI.NumberTheory.Transcendence.IteratedPeriods.AxisCoordinates E A t a)
    (k : OAI.NumberTheory.Transcendence.IteratedPeriods.AxisCoordinates K B s b)
    (differentials : Basis κ B Ω[B⁄K])
    (hd : ∀ l, differentials l = D K B (s l))
    (square : ∃ φ : E →+* K, u.comp (algebraMap E A) = (algebraMap K B).comp φ)
    (l d x) :
    op W (upstairs F u) (b l) d (pullClass W F u d x) =
      ∑ i, differentials.repr (D K B (u (t i))) l •
        pullClass W F u d (op W F (a i) d x) := by
  apply (map W (upstairs F u) d).injective
  simp only [op_eq,map_pull,map_sum,map_smul (map W (upstairs F u) d)]
  exact AxisCoordinates.katz_base_change _ h (fun i => transverse ..)
    k (fun l => transverse ..) differentials hd square l W d _

theorem leibniz
    (h : OAI.NumberTheory.Transcendence.IteratedPeriods.AxisCoordinates E A t a)
    (c : Basis ι A Ω[A⁄E]) (hc : ∀ i, c i = D E A (t i))
    (i d r x) :
    op W F (a i) d (r • x) =
      r • op W F (a i) d x + c.repr (D E A r) i • x := by
  apply (map W F d).injective
  simp only [op_eq,map_smul (map W F d),map_add]
  exact (transverse F (a i)).katz_smul (h.deriv c hc i r) _

end

variable [IsRegularRing A]
  {E : Type} [CommRing E] [Algebra E A] {ι : Type} [Fintype ι]
  {t : ι → A} {a : ι → Axis A}
attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg

theorem reads
    (h : OAI.NumberTheory.Transcendence.IteratedPeriods.AxisCoordinates E A t a) :
    ∃ L : Wall E (compact F) ι, ComputesConnection E _ t L ∧
      ∀ i d x,
        op W F (a i) d ((map W F d).symm (L.p.hcell W d x)) =
          (map W F d).symm ((L.q i).hcell W d x) := by
  obtain ⟨L,r,e⟩ := h.reads (compact F) (fun i => transverse ..)
  refine ⟨L,r,fun i d x => ?_⟩
  apply (map W F d).injective
  rw [op_eq]
  exact (congrArg _ ((map W F d).apply_symm_apply (L.p.hcell W d x))).trans
    ((e i W d x).trans ((map W F d).apply_symm_apply ((L.q i).hcell W d x)).symm)

end Log
end OAI.NumberTheory.Transcendence.IteratedPeriods.Katz
