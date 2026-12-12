module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.CoordinateStalk
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.SimultaneousJets
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.SplitDifferentials

/-! # Katz roof geometry -/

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

namespace AxisCoordinates

variable [Fintype ι] (h : AxisCoordinates E A t a)

section
variable (M : LogFam (units (Sp A))) (z : M.X)

abbrev base (E : Type) [CommRing E] [Algebra E A] (t : ι → A) (i : ι) :=
  M.baseForm (ground E A) (dx E (t i)) z ()

include h

lemma fil (tr : ∀ i, M.Unimodular (a i).proj (a i).dt) :
    Fil (M.allows_rel (ground E A) z).map
      (fun i => ((M.absDiff (ground E A)).stalk z).gen (base M z E t i)) := by
  classical
  obtain ⟨b,hb⟩ := h.germ_basis (M.π.hom z)
  choose v hv using fun i => tr i z
  let g (i) : ((M.absDiff (ground E A)).stalk z).Omega →ₗ[M.X.Os z]
      ((M.absDiff (a i).proj).stalk z).Omega := (h.allows_abs M i z).omegaMap
  refine fil_tower (base M z E t)
    (fun i => (v i).comp (g i))
    (M.tower (ground E A) z) b (fun i => by rw [hb]; rfl)
    (fun i j => ?_)
  refine (congrArg (v i) (h.base_test M i z j)).trans ?_
  rw [apply_ite (v i),hv,map_zero]
  simp [eq_comm]

lemma probe (tr : ∀ i, M.Unimodular (a i).proj (a i).dt) :
    Probe (M.allows_rel (ground E A) z).map
      (fun i => ((M.absDiff (ground E A)).stalk z).gen (base M z E t i))
      (fun i => (h.allows_abs M i z).map)
      (fun i => (M.allows_rel (a i).proj z).jet
        (M.baseForm (a i).proj (a i).dt z ())) where
  toFil := h.fil M z tr
  comm i x := CDGA.Hom.congr_f
    ((M.allows_rel (a i).proj z).map_comp (h.allows_abs M i z)).symm x
  self i := by
    classical
    refine ((h.allows_abs M i z).map_ι (base M z E t i)).trans ?_
    rw [base,h.base_test,ite_eq_left rfl]
    rfl
  other i j ne := by
    classical
    refine ((h.allows_abs M i z).map_ι (base M z E t j)).trans ?_
    rw [base,h.base_test,ite_eq_right ne,map_zero]

end

variable (F : J ⥤ LogFam (units (Sp A)))

abbrev dt (E : Type) [CommRing E] [Algebra E A] (t : ι → A) :
    Forms (forms (F ⋙ post (ground E A))) ι :=
  fun j z i => (jet F (ground E A) (dx E (t i))).w j z

include h

omit [Fintype ι] in
lemma cut i :
    (absDiffs F (ground E A)).Allows (absDiffs F (a i).proj) (.id _) :=
  fun _ => h.allows_abs _ i

lemma kit (tr : ∀ i, Transverse F (a i).proj (a i).dt) :
    JetData (abs_allows F (ground E A)).map (dt F E t)
      (fun i => (h.cut F i).map)
      (fun i => jet F (a i).proj (a i).dt) where
  probe j z := h.probe (F.obj j) z (fun i => (tr i).unimodular j)
  reg i := (tr i).regular

/-- Log version: any diagram transverse to the coordinate directions. -/
lemma reads (tr : ∀ i, Transverse F (a i).proj (a i).dt) :
    ∃ L : Wall E F ι, ComputesConnection E F t L ∧
      ∀ i (W : Cell J) d x,
        LogFam.conn F (a i).proj (a i).dt W d (L.p.hcell W d x) = (L.q i).hcell W d x := by
  have k := h.kit F tr
  exact ⟨k.roof, {
    basis := h.germ_basis
    exactness := k.sharp
    nonneg := fun j => k.isGE j ((F.obj j).absDiff (ground E A)).isGE
    qiso := k.qiso
    iso := k.qiso.bijective_hcell
  }, k.conn⟩

variable (X : J ⥤ SchFT A) (sm : ∀ j, Smooth (X.obj j).π)

include sm

theorem certified : Certified E t X a := by
  have tr := fun i => (a i).transv sm
  obtain ⟨L,H,conn⟩ := h.reads _ tr
  refine ⟨⟨L,H,fun i W d x => ?_⟩,fun b hb i W d s x => ?_⟩
  · apply (W.mapN X d).injective
    rw [Axis.op_eq]
    exact (congrArg _ ((W.mapN X d).apply_symm_apply (L.p.hcell W d x))).trans
      ((conn i W d x).trans ((W.mapN X d).apply_symm_apply ((L.q i).hcell W d x)).symm)
  · apply (W.mapN X d).injective
    simp only [Axis.op_eq,map_smul (W.mapN X d),map_add]
    exact (tr i).katz_smul (h.deriv b hb i s) _

end AxisCoordinates
end OAI.NumberTheory.Transcendence.IteratedPeriods
