module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.RelationDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.LineChevalley
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
import OAI.NumberTheory.Transcendence.MumfordTate.G.Torsor
import OAI.NumberTheory.Transcendence.Groups.RSys.ProjTorsor
import OAI.NumberTheory.Transcendence.Groups.Group.Equations

/-!
# Tensor relations

Given the Hodge characterization of invariants and the Tate twist
condition yielding a Chevalley vector, derive the ideal statement
from comparison.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix MumfordTate

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

section

variable {I : Type*} (X : RSys K I n)

lemma eval_isInvariant_iff (e : TensorExpr) (v) :
    (X.eval e).IsInvariant v ↔ IsRationalPoint ℚ v ∧
      ∀ g ∈ X.group, (e.eval g).val *ᵥ v = v := by
  rw [isInvariant_iff_group, group_eval]
  simp

lemma tensorSolutions_eq_torsor (hc : VectorChevalley X.group) :
    tensorSolutions X.P (fun e => (X.eval e).IsInvariant) = X.torsor := by
  ext q
  constructor
  · intro hq
    obtain ⟨e, v, hr, -, he⟩ := hc
    rw [mem_torsor, he, map_mul, map_inv, Units.val_mul, ← mulVec_mulVec,
      hq e v ((X.eval_isInvariant_iff e v).mpr ⟨hr, fun g => (he g).mp⟩),
      mulVec_mulVec, Units.inv_mul, one_mulVec]
  · intro hq e v hv
    have hm : e.eval q ∈ (X.eval e).torsor := by
      rw [torsor_eval]; exact ⟨_, hq, rfl⟩
    exact hv.torsor_mulVec hm

end

variable {X : Sys K n} {t : Sys K Unit}

lemma Comparison.tensorRelations [NumberField K] [TensorEquationTheorem]
    (h : X.Comparison) (hc : VectorChevalley (X.mt RI.hod))
    (hv : ∀ e v, X.IsHodgeTensor e v ↔ ((X.restrict qbar RI.hod).eval e).IsInvariant v) :
    X.TensorRelations := by
  have hz : X.IsHodgeTensor .one 0 :=
    (hv _ _).mpr (isInvariant_iff_group.mpr ⟨isRationalPoint_zero, fun _ _ => mulVec_zero _⟩)
  have hr (e v) (h : X.IsHodgeTensor e v) :
      IsRationalPoint qbar v ∧ IsRationalPoint qbar ((e.eval X.P).val *ᵥ v) := by
    rw [hv] at h
    exact ⟨h.rat.of_rat _, h.rat_dR⟩
  have sol : tensorSolutions X.P X.IsHodgeTensor = zClosureOver qbar {X.P} := by
    rw [funext₂ fun e v => propext (hv e v)]
    rw [← h.group_restrict_qbar] at hc
    exact ((X.restrict qbar RI.hod).tensorSolutions_eq_torsor hc).trans
      h.generic_restrict_qbar.symm
  exact {
    algebraic h := (hr _ _ h).2
    locus := sol
    ideal := by
      rw [hodgeTensorIdeal, TensorEquationTheorem.span _ _ _ hz hr,
        sol, GLRelations_zClosureOver]
    polynomial := by
      intro e v h i
      obtain ⟨p, hp⟩ := TensorEquationTheorem.exists_poly qbar e v _
        (hr _ _ h).1 (hr _ _ h).2 i
      exact ⟨p, Ideal.subset_span ⟨e, v, h, i, hp⟩, hp⟩
  }

lemma TensorRelations.elimination (h : (X.sum t).TensorRelations) :
    (X.sum t).hodgeTensorIdeal.comap (adjoinTateCoords n) = GLRelations qbar {X.P} := by
  rw [h.ideal]
  ext p
  simp only [Ideal.mem_comap, mem_GLRelations, Set.mem_singleton_iff, forall_eq,
    adjoinTateCoords, MvPolynomial.aeval_rename, sum_P]
  congr! 3
  funext ⟨b, i, j⟩
  cases b <;> rfl

lemma TensorRelations.relations [NumberField K] (h : (X.sum t).TensorRelations)
    (hX : X.Comparison) (hs : (X.sum t).Comparison) :
    X.Relations t := by
  let x := X.restrict qbar RI.hod
  let y := t.restrict qbar RI.hod
  have e : zClosureOver qbar {X.P} = x.torsor := hX.generic_restrict_qbar
  have s : (X.sum t).hodgeTensorSolutions = (x.sum y).torsor :=
    h.locus.trans hs.generic_restrict_qbar
  refine ⟨h, ?_, ?_, h.elimination⟩
  · intro g
    rw [e, s]
    exact fun hg => ⟨_, Subtype.property _, _, x.eq_glSum_projTorsor y ⟨g, hg⟩⟩
  · intro a
    rw [e, s]
    intro ha
    obtain ⟨q, hq⟩ := (x.generatedBy_sum_left y).surjective_projTorsor ⟨a, ha⟩
    have eq := x.eq_glSum_projTorsor y q
    rw [hq] at eq
    exact ⟨_, eq ▸ q.prop⟩

end OAI.NumberTheory.Transcendence.Groups.RSys
