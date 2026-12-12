module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
import OAI.NumberTheory.Transcendence.Groups.Tangent.Field
public import OAI.NumberTheory.Transcendence.MixedTate.Joint.More
public import OAI.NumberTheory.Transcendence.MixedTate.PeriodTheorem
public import OAI.NumberTheory.Transcendence.MixedTate.PeriodValues
import OAI.NumberTheory.Transcendence.MixedTate.Joint.KummerBasic
import OAI.NumberTheory.Transcendence.Groups.Affine.Rational
import OAI.NumberTheory.Transcendence.Groups.RSys.Entry

/-! # Proofs of the additional period results -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups RSys

variable {n : Type} [DecidableEq n] [Fintype n]

open Arith Matrix MvPolynomial in
theorem IndividualPeriods.assemblyStep (h : JointAmbient) (b : AlgebraicBounds)
    [MumfordTate.HComparisonTheorem] :
    IndividualPeriods := by
  intro n _ _ X hx
  have hm : matrixField qbar X.P ≤ jointField :=
    hx.elim (fun hh => (Pred.matrixField_le_periodField hh).trans le_sup_left)
      (fun hh => (Pred.matrixField_le_periodField hh).trans le_sup_right)
  have hg := hx.elim (Pred.apply_le (JointPackage.left h)) (Pred.apply_le (JointPackage.right h))
  have ht := MumfordTate.HComparisonTheorem.comparison hg
  refine ⟨ht.mhs, ht.group_eq, ht.generic, ht.generic.trdeg, ?_, ?_⟩
  · have hd : DefinedOver qbar X.torsor := ht.generic ▸ definedOver_zClosureOver
    exact (hd.injective_rpoint_iff (x := ⟨_, X.P_mem_torsor⟩)).mpr ht.generic.ge
  · let v (x : GL n ℂ) (i : n × n) := x i.1 i.2
    have rv : Regular v := by unfold v; apply regular_pi; intro i; fun_prop
    have ev : EquivariantOver qbar v := fun _ _ _ => rfl
    intro d
    obtain ⟨C,hC,h⟩ := b.fixed _ (v X.P) (fun i => isAlgebraic_algebraMap
      (⟨_,matrixField_le_iff.mp hm i.1 i.2⟩ : jointField)) d
    refine ⟨C,hC,?_⟩
    rintro f hf ⟨x,hx,ne⟩
    rw [← ht.generic] at hx
    exact h f hf fun he =>
      ne ((rv.mv_aeval f).eq_zero_of_mem_zClosureOver
        (ev.mv_aeval f) (by simpa using he) hx)

theorem KummerAddenda.assemblyStep (a : PeriodKummer) (p : PeriodOverlap)
    [Goursat.{0}] : KummerAddenda := by
  have ka := (KummerResult.in_A a)
  have kt (z : logSpace) := (KummerResult.in_T a z).mpr z.prop
  have ta := tate_of_kummer IsOneMotivic.tensorClosed (ka 0)
  have tt := tate_of_kummer tensorClosed_isMixedTate (kt 0)
  have one : IsAllKummer ≤ IsOneMotivic :=
    fun _ _ _ _ h => h _ IsOneMotivic.tensorClosed ta ka
  have mixed : IsAllKummer ≤ IsMixedTate :=
    fun _ _ _ _ h => h _ tensorClosed_isMixedTate tt kt
  have closed : IsAllKummer.TensorClosed := {
    unit := fun _ hc _ _ => hc.unit
    sum := fun _ _ _ _ _ _ _ _ hx hy p hc t k => hc.sum (hx p hc t k) (hy p hc t k)
    tens := fun _ _ _ _ _ _ _ _ hx hy p hc t k => hc.tens (hx p hc t k) (hy p hc t k)
    dual := fun _ _ _ _ hx p hc t k => hc.dual (hx p hc t k)
    subquotient := fun _ _ _ _ _ _ _ _ hx h p hc t k => hc.subquotient (hx p hc t k) h
  }
  have all (z : logSpace) : IsAllKummer (kummer z) := fun _ _ _ hk => hk z
  have ring : IsAllKummer.periodRing = logRing :=
    le_antisymm
      ((le_inf (Pred.periodRing_mono one) (Pred.periodRing_mono mixed)).trans
        (OverlapResult.ring_intersection p).le)
      (logRing_le_periodRing closed fun _ h => all ⟨_,h⟩)
  refine ⟨closed,one,mixed,fun _ _ h _ => h,all,ring, ?_, ?_, ?_, ?_⟩
  · rw [Pred.periodField,ring]
    apply eq_of_forall_ge_iff
    intro F
    rw [IntermediateField.adjoin_le_iff]
    exact logRing_le_toSubalgebra
  · intro L h
    apply eq_of_forall_ge_iff
    intro F
    rw [IntermediateField.adjoin_le_iff, Set.insert_subset_iff, Set.range_subset_iff, logField_le]
    constructor
    · rintro ⟨ht,hl⟩ z hz
      let u := logExp ⟨z,hz⟩
      obtain ⟨n,he⟩ := Complex.exp_eq_exp_iff_exists_int.mp (show Complex.exp z = _ from (h u).symm)
      rw [he]
      exact F.add_mem (hl u) (F.mul_mem (F.intCast_mem _) ht)
    · exact fun hall => ⟨hall tatePeriod_mem_logSpace, fun u => hall (by rw [h]; exact u.val.prop)⟩
  · intro n _ _ X z w e hz
    obtain ⟨f,hf,hb,-⟩ := (kummer_iso_iff w z).mpr e.symm
    exact (hf.isomorphic hb).generatedBy.trans hz
  · intro n _ _ T hT
    obtain ⟨b,J,hj⟩ := KummerPart.exists_of_subset hT (Set.Subset.refl _)
    exact ⟨b,J,hj,hj.generated _ IsOneMotivic.tensorClosed ta (fun z _ => ka z)⟩

open Curves MumfordTate

private theorem log_dep (e : Exponential.LogAI.{0}) (z : logSpace)
    (h : z.val ∈ IntermediateField.adjoin qbar {tatePeriod}) : kummerClass z = 0 := by
  rw [kummerClass_eq_zero]
  by_contra hz
  have hai : AlgebraicIndependent qbar (fun i => Option.elim i z.val (fun _ : Unit => tatePeriod)) := by
    apply e
    · exact Option.rec z.prop (fun _ => tatePeriod_mem_logSpace)
    exact linearIndependent_option.mpr ⟨.of_subsingleton () tatePeriod_ne_zero,
      (show z.val ∉ Submodule.span ℚ (Set.range (fun _ : Unit => tatePeriod)) by simpa)⟩
  have ht := (AlgebraicIndependent.option_iff.mp hai).2
  rw [Set.range_const, ← IntermediateField.transcendental_adjoin_iff] at ht
  exact ht (isAlgebraic_algebraMap (⟨_,h⟩ : IntermediateField.adjoin qbar {tatePeriod}))

theorem MZVSystems.assemblyStep [FreeLine]
    (h : JointAmbient) (e : Exponential.LogAI.{0}) (hp : MTPaths) (hr : Hoffman.Realization) :
    MZVSystems := by
  change JointPackage _ _ _ at h
  let P := IntermediateField.adjoin qbar {tatePeriod}
  let F : TMatrix.Family := fun _ _ _ q =>
    IsMixedTate q.toSys ∧ ∀ i j, q.deg i - q.deg j = 1 → q.unip i j ∈ P
  have within : F.Within HGeometric := fun _ _ _ _ hq => Pred.apply_le h.right hq.1
  obtain ⟨ι,x,hx,hi⟩ := within.exists_generators h.ambient
  have ha : logField ≤ shortField HGeometric :=
    (logRing_le_toSubalgebra.mp
      (h.log_left.trans (Pred.periodRing_le_periodField _))).trans h.short
  have hl : P ≤ shortField HGeometric := IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr (ha (mem_logField tatePeriod_mem_logSpace)))
  let L := P ⊔ IntermediateField.adjoin qbar (Set.range x)
  have hd : IntermediateField.LinearDisjointOver P (shortField HGeometric) L :=
    .of_polynomial hl hi
  have ht : tatePeriod ∈ L := hd.le_right (IntermediateField.subset_adjoin _ _ rfl)
  have closed := tensorClosed_isMixedTate.inf (tensorClosed_matrixField_le L)
  refine ⟨_,closed,inf_le_left,⟨tate_of_kummer tensorClosed_isMixedTate
    (h.tateKummer.mpr tatePeriod_mem_logSpace),tate_field_iff.mpr ht⟩, ?_, ?_⟩
  · rintro z ⟨-,hz⟩
    exact log_dep e z (hd.inf_eq.le ⟨ha (mem_logField z.prop), (kummer_field_iff.mp hz).2⟩)
  · intro s hs
    apply closed.entry
    refine Paths.mzv_mem hr _ (fun n i j =>
      Pred.mem_periodRing (X := (liMatrix 1 n).toSys) ?_ i j) s hs
    have hm := hp.liMatrix (ξ := 1) qbar.one_mem n
    refine ⟨hm, hx.matrixField_le _ ht
      (fun _ _ _ _ hq i j hdg => hd.le_right (hq.2 i j hdg))
      (fun i => IntermediateField.adjoin_le_iff.mp le_sup_right (Set.mem_range_self i))
      ⟨hm,fun i j hdg => ?_⟩⟩
    obtain ⟨q,hq⟩ := liMatrix_adjacent n i j hdg
    rw [← hq, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ _

end OAI.NumberTheory.Transcendence.MixedTate
