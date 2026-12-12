module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.Connection
import OAI.NumberTheory.Transcendence.Geo.Log.RingForms
import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler

/-! # Base coordinate stalk calculation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open IteratedPeriods.Katz

open CategoryTheory

variable {ι J : Type} [SmallCategory J] {S : Sites.{0} J}

open AlgebraicGeometry LogFam LogSch Module
open OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber KaehlerDifferential

variable {E A : Type} [CommRing E] [CommRing A] [Algebra E A]
  {t : ι → A} {a : ι → Axis A}

variable (E) in
abbrev stem (x : Sp A) := (ground E A).family.diff.stalk x

abbrev value (x : Sp A) := ((Sp A).𝒪.eval _ x ()).comp (spScalars A)

variable (E) in
lemma germ (x : Sp A) :
    ∃ L : Ω[A⁄E] →ₛₗ[value x] (stem E x).Omega,
      IsBC (value x) L ∧ ∀ s, L (D E A s) = dx E s x () := by
  let f := algebraMap E A
  let X := (ground E A).family
  have sq : X.π.hom ≫ 𝟙 (Sp E) = 𝟙 (Sp A) ≫ Sp.map f :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  let : IsIso (𝟙 (Sp E)) := IsIso.id _
  let : IsIso (𝟙 (Sp A)) := IsIso.id _
  have m := affineModel_spCoord X f _ _ sq (unitsMap_strict _)
  have g := m.model x ⟨trivial⟩
  obtain ⟨e,de⟩ : ∃ e : Ω[A⁄E] ≃ₗ[A] (rd f).Omega, ∀ s, e (D E A s) = (rd f).dx s :=
    Diff.exists_ordEquiv (Prelog.trivHom (Prelog.triv A) f)
  have bc := g.bc.comp ((IsBC.iff_bijective_id e.toLinearMap).mpr e.bijective)
  let L := g.allows.omegaMap.comp e.toLinearMap
  refine ⟨L,bc,fun s => ?_⟩
  change g.allows.omegaMap (e (D E A s)) = _
  rw [de,g.allows.omegaMap_dx]; rfl

lemma AxisCoordinates.germ_basis (h : AxisCoordinates E A t a) (x : Sp A) :
    ∃ b : Basis ι ((Sp A).Os x) (stem E x).Omega, ∀ i, b i = dx E (t i) x () := by
  obtain ⟨b,hb⟩ := h.basis
  obtain ⟨L,g,eq⟩ := germ E x
  exact ⟨g.basis b,fun i => by rw [g.basis_apply,hb,eq]⟩

lemma formula [Fintype ι] (b : Basis ι A Ω[A⁄E]) (hb : ∀ i, b i = D E A (t i))
    (x : Sp A) (s : A) :
    dx E s x () = ∑ i, value x (b.repr (D E A s) i) • dx E (t i) x () := by
  obtain ⟨L,-,eq⟩ := germ E x
  simpa only [map_sum,LinearMap.map_smulₛₗ,hb,eq] using congrArg L (b.sum_repr (D E A s)).symm

namespace AxisCoordinates
variable (h : AxisCoordinates E A t a)
include h

lemma post_factor i : ∃ u, (a i).proj ≫ u = ground E A := by
  obtain ⟨σ,e⟩ := h.factor i
  refine ⟨unitsMap (Sp.map σ),?_⟩
  rw [Axis.proj, ← unitsMap_comp, ← Sp.map_comp,e]

lemma allows i x : (stem E x).Allows ((a i).proj.family.diff.stalk x) (.id _) := by
  obtain ⟨u,e⟩ := h.post_factor i
  unfold stem
  rw [← e]
  exact (a i).proj.family.allows_rel u x

lemma dx_axis i x s :
    (h.allows i x).omegaMap (dx E s x ()) =
      ((a i).proj.family.diff.stalk x).dx (value x s) :=
  (h.allows i x).omegaMap_dx _

lemma dx_diag [DecidableEq ι] i x j :
    (h.allows i x).omegaMap (dx E (t j) x ()) =
      if j = i then (a i).dt x () else 0 := by
  rw [h.dx_axis]
  split
  · subst j
    rw [← h.self]; rfl
  · rename_i g
    obtain ⟨c,ec⟩ := h.other i j g
    have hz : HasDeriv (a i).proj (a i).dt (spScalars _ (t j)) 0 := by
      rw [← ec, ← unitsMap_mapSec]
      exact .constBase _
    exact (hz x).trans (zero_smul ..)

lemma deriv [Fintype ι] (b : Basis ι A Ω[A⁄E]) (hb : ∀ i, b i = D E A (t i))
    (i) (s : A) :
    HasDeriv (a i).proj (a i).dt (spScalars A s)
      (spScalars A (b.repr (D E A s) i)) := by
  classical
  intro x
  have g := congrArg (h.allows i x).omegaMap (formula b hb x s)
  rw [h.dx_axis,map_sum] at g
  simp only [LinearMap.map_smulₛₗ,h.dx_diag,smul_ite,smul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at g
  exact g

lemma allows_abs (M : LogFam (units (Sp A))) i :
    (M.absDiff (ground E A)).Allows (M.absDiff (a i).proj) (.id _) := by
  obtain ⟨u,e⟩ := h.post_factor i
  rw [← e]
  change (M.π ≫ (a i).proj ≫ u).family.diff.Allows _ _
  rw [← Category.assoc]
  exact (M.π ≫ (a i).proj).family.allows_rel u

lemma base_test [DecidableEq ι] (M : LogFam (units (Sp A))) i z j :
    (h.allows_abs M i z).omegaMap (M.baseForm (ground E A) (dx E (t j)) z ()) =
      if j = i then M.baseForm (a i).proj (a i).dt z () else 0 := by
  let x := M.π.hom z
  calc
    _ = (M.allows_base (a i).proj z).omegaMap
        ((h.allows i x).omegaMap (dx E (t j) x ())) :=
      ((h.allows_abs M i z).omegaMap_comp (M.allows_base _ z) _).symm.trans
        ((M.allows_base (a i).proj z).omegaMap_comp (h.allows i x) _)
    _ = _ := by
      rw [h.dx_diag]
      split
      · rfl
      · exact map_zero _

end AxisCoordinates
end OAI.NumberTheory.Transcendence.IteratedPeriods
