module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC.Ratio
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
import OAI.NumberTheory.Langlands.FiniteInd
import OAI.NumberTheory.Langlands.Param.Unitary

/-!
# Globalization of the phase comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC

open BZ FiniteRS

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

structure Lift (f : F →+* E) (v : FinPlace F) (w : FinPlace E) where
  l : ClosureHom v.Comp w.Comp
  hc : Continuous l.base
  eqn (x : F) : l.base (algebraMap F v.Comp x) = algebraMap E w.Comp (f x)

class Lifts : Prop where
  exists_lift {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (f : F →+* E) (v : FinPlace F) (w : FinPlace E)
    (h : w.restrict f = v) : Nonempty (Lift f v w)

variable {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

class IndUnitary : Prop where
  ind {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}
    (a : MotionArc K ι ι') {P : Param (ZF K ι')} (hp : P.Unitary) :
    (P.ind a.map).Unitary

variable {K} [HasLoc K] [HasCoeff K] [WeakRec K]
  (a : MotionArc K ι ι') (P : Param (ZF K ι'))

def low (v : FinPlace F) : MerUnits :=
  (r K ι v).std ((P.ind a.map).locFin v) /
    (r K ι v).std ((Param.ind 1 a.map).locFin v)

def high (w : FinPlace E) : MerUnits :=
  (r K ι' w).std (P.locFin w) / (r K ι' w).std 1

variable [ScRec.AllFormal] [PairTheory]

variable (v : FinPlace F) (w : FinPlace E)

def lower (l : Lift a.f.base v w) : MerUnits :=
  let m := (LocalWeil.map l.l l.hc).prodMap (.id SU2)
  (r K ι v).std ((P.locFin w).ind m) / (r K ι v).std (Param.ind 1 m)

lemma compare_iff (l : Lift a.f.base v w)
    (χ : LocalChar w.Comp) (e : P.locFin w = χ.toParam.sp 0) :
    lower a P v w l = high P w ↔
      (r K ι v).phase l.l l.hc χ = (r K ι v).phase l.l l.hc 1 := by
  rw [lower, high]
  have one : (1 : LocalChar w.Comp).toParam.sp 0 = 1 := by
    rw [LocalChar.toParam_one, Param.one_sp_zero]
  rw [e,← one,Param.ind_sp _ (Line.good ..),Param.ind_sp _ (Line.good ..),
    ScRec.std_line,ScRec.std_line]
  exact div_eq_div_iff_div_eq_div

variable [AllClassification] [LocMackey K]

lemma low_eq {I : Type} [Fintype I] (g : I → FinPlace E)
    (hg : Function.Injective g)
    (hs : ∀ w, w.restrict a.f.base = v ↔ w ∈ Set.range g)
    (l : ∀ i, Lift a.f.base v (g i)) :
    low a P v = ∏ i, lower a P v (g i) (l i) := by
  obtain ⟨_,h⟩ := LocMackey.fin a v g hg hs (fun i => (l i).l)
    (fun i => (l i).hc) (fun i => (l i).eqn)
  let b := fun i => (LocalWeil.map (l i).l (l i).hc).prodMap (.id SU2)
  have e (Q : Param (ZF K ι')) :
      (Q.ind a.map).locFin v = ∑ i, (Q.locFin (g i)).ind (b i) :=
    Q.ind_mackey (fun i => locFin K ι' (g i)) b
      ⟨a.map_isOpenEmbedding,inferInstance⟩
      (fun _ => .prodMap (Line.good ..) .id) h
  rw [low,e,e,ScRec.std_sum,ScRec.std_sum,← Finset.prod_div_distrib]
  rfl

abbrev Over := {w : FinPlace E // w.restrict a.f.base = v}

variable [Lifts] [ScRec.Balanced] [LocalReciprocity] [LocalTate]

lemma low_unram (hu : ∀ w, w.restrict a.f.base = v →
      ∃ χ : LocalChar w.Comp, χ.Unramified ∧ P.locFin w = χ.toParam.sp 0) :
    low a P v = ∏ w : Over a v, high P w := by
  let l := fun w : Over a v => (Lifts.exists_lift _ _ _ w.prop).some
  have hs : ∀ w, w.restrict a.f.base = v ↔ w ∈ Set.range (Subtype.val (p := _)
      : Over a v → _) :=
    fun w => ⟨fun h => ⟨⟨w,h⟩,rfl⟩,by rintro ⟨u,rfl⟩; exact u.prop⟩
  rw [low_eq a P v _ Subtype.val_injective hs l]
  apply Finset.prod_congr rfl
  intro w _
  obtain ⟨χ,hχ,e⟩ := hu w w.prop
  rw [compare_iff _ _ _ _ _ χ e]
  exact (conducts K ι v).phase_unram _ hχ

variable [Corr K] [IndUnitary K] (R : Ratio K)
include R

lemma Ratio.low_single (hp : P.Unitary) (hd : P.dim = 1)
    (h : ∀ w, w.restrict a.f.base ≠ v →
      ∃ χ : LocalChar w.Comp, χ.Unramified ∧ P.locFin w = χ.toParam.sp 0) :
    low a P v = ∏ w : Over a v, high P w := by
  have h1 : FiniteProduct (high P) (R.val P / R.val (1 : Param (ZF K ι'))) :=
    (R.compare P hp).div (R.compare 1 Param.unitary_one)
  have h2 := (R.compare _ (IndUnitary.ind a hp)).div
    (R.compare _ (IndUnitary.ind a Param.unitary_one))
  rw [R.ind a hp Param.unitary_one (by rw [hd,Param.dim_one])] at h2
  exact h2.single (h1.fiber (fun w => w.restrict a.f.base)) v fun u hu =>
    low_unram a P u fun w hw => h w (by rw [hw]; exact hu)

lemma Ratio.phase [Single] (hw : ∀ u, u.restrict a.f.base = v ↔ u = w)
    (l : Lift a.f.base v w) (χ : LocalChar w.Comp) :
    (r K ι v).phase l.l l.hc χ = (r K ι v).phase l.l l.hc 1 := by
  apply (conducts K ι v).phase_all
  intro η hη
  obtain ⟨Q,hq,hd,e,h⟩ := one_place (K := K) ι' w η hη
  rw [← compare_iff a Q v w l η e]
  let : Unique (Over a v) :=
    ⟨⟨⟨w,(hw w).mpr rfl⟩⟩,fun u => Subtype.ext ((hw u).mp u.prop)⟩
  have hi : low a Q v = high Q w := by
    rw [R.low_single a Q v hq hd (fun u hu => h u ((hw u).not.mp hu)), Fintype.prod_unique]
    rfl
  rw [low_eq a Q v (fun _ : Unit => w) (Function.injective_of_subsingleton _)
    (fun u => by simp [hw,eq_comm]) (fun _ => l), Fintype.prod_unique] at hi
  exact hi

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC
