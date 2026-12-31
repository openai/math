module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.MeasuredOp
import OAI.NumberTheory.Langlands.ULPlan.TensorFun
import OAI.NumberTheory.Langlands.FunctorExt
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub

/-!
# Unrestricted step

The untrimmed generic category in an arithmetic limit is the unrestricted
rank step on the generic components (see `ALim.under`). We will also want
the analogous identification of its opposite as the unrestricted step on
the opposite components, to use for enlargement in section orientation when
the arithmetic is in emitter orientation. Here we make both identifications,
including that as tensor functors the raw-sequences projections agree through
these equivalences.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime

open ArithmeticIntersections Arith
open scoped Ac Topology

private structure Projects {C D : Ac} [Abel C] [Abel D] (F : AF C D) : Prop where
  exact : F.Exact
  eso : F.EssSurj
  cuts : ∀ X, Function.Surjective (F.sub (X := X))

private theorem Projects.op {C D : Ac} [Abel C] [Abel D] [Abel C.op] [Abel D.op]
    {F : AF C D} (h : Projects F) : Projects F.op where
  exact := F.exact_op.mpr h.exact
  eso Y := by
    obtain ⟨X, ⟨e⟩⟩ := h.eso Y.unop
    exact ⟨X.op, ⟨e.op.symm⟩⟩
  cuts X S := by
    obtain ⟨B, k⟩ := h.cuts X.unop S.unop
    exact ⟨B.op, (h.exact.op_sub B).symm.trans ((congrArg Sb.op k).trans (Sb.op_unop S))⟩

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]

section
variable {C : I → Ac.{0}} [∀ i, Tensor (C i)] [∀ i, Abel (C i)]
  [∀ i, Measured (C i)] [∀ i, TensorMeasured (C i)]
  {D : Ac.{0}} [Tensor D]

variable (F : TFun (U.ranked C).Seq D)

private theorem compare_raw (h : F.toAF.Inverts (U.ranked C).negligible.Weak) :
    (U.ranked C).qT.seq ((U.ranked C).descT F h) = F := by
  let G := (U.ranked C).descT F h
  refine TFun.hext (fun _ => rfl) (fun f => heq_of_eq ((U.ranked C).quo.desc_map _ h f))
    (fun X Y => heq_of_eq (IsoA.ext ?_)) (heq_of_eq (IsoA.ext ?_))
  · change _ ≫ₐ G.map (aid _) = _
    rw [G.map_aid]
    exact Mor.seq_aid _
  · change _ ≫ₐ G.map (aid _) = _
    rw [G.map_aid]
    exact Mor.seq_aid _

-- As in ../../../Under, for both orientations.
private theorem compare [Abel D] [Measured D]
    (proj : Projects F.toAF)
    (lim : ∀ X, Filter.Tendsto (fun i => len _ ((U.ranked C).eval i X)) U.f (𝓝 (len _ (F X)))) :
    ∃ u : TFun (U.ranked C).cat D, u.Scales 1 ∧ u.IsEquiv ∧ (U.ranked C).qT.seq u = F := by
  obtain ⟨ex, eso, cuts⟩ := proj
  have measure (X) : len _ (F X) = len _ ((U.ranked C).q X) :=
    tendsto_nhds_unique (lim X) (U.ranked_transfers _ ((U.ranked C).q X))
  have inv : F.toAF.Inverts (U.ranked C).negligible.Weak := by
    apply Serre.inverts ex
    intro X hX
    apply Measured.faithful
    refine (measure X).trans ?_
    rw [(U.ranked C).len_eq]
    exact (congrArg ENNReal.toReal hX).trans ENNReal.toReal_zero
  let u := (U.ranked C).descT F inv
  have scales : u.Scales 1 := AF.scales_one_iff.mpr
    ⟨(U.ranked C).desc_exact F.toAF inv ex, fun X => measure ((U.ranked C).repr X)⟩
  have agree : (U.ranked C).qT.seq u = F := compare_raw F inv
  refine ⟨u, scales, ⟨?_, scales.faithful_one, ?_⟩, agree⟩
  · apply scales.faithful_one.full_of_sub_surjective
    intro X S
    rw [← agree] at cuts
    obtain ⟨T, h⟩ := cuts ((U.ranked C).repr X) S
    exact ⟨_, ((U.ranked C).q_exact.seq_sub u.toAF T).symm.trans h⟩
  · intro Y
    obtain ⟨X, e⟩ := eso Y
    exact ⟨(U.ranked C).q X, e⟩
end

variable {R : I → Arith} {T L : Arith} {s : Map T L} (l : ALim U R s)

omit [Serre.Available] in
private theorem projection : Projects l.g.toAF where
  exact := l.exact
  eso := l.eso
  cuts X S := by
    obtain ⟨T, h⟩ := l.cuts X S
    exact ⟨_, h⟩

/-- Identification in forward orientation. -/
public theorem unrestricted :
    let P := U.ranked fun i => (R i).G
    ∃ u : TFun P.cat L.G, u.Scales 1 ∧ u.IsEquiv ∧ P.qT.seq u = l.g :=
  compare _ (projection l) l.rank

variable [∀ i, Abel (R i).G.op] [Abel L.G.op]

/-- Identification in opposite orientation. The raw source categories
`P.Seq` and `(GSeq U R).op` are literally the same with tensor:
bounded families, arrows backwards, pointwise tensor. -/
public theorem unrestricted_op :
    let P := U.ranked fun i => (R i).G.op
    ∃ u : TFun P.cat L.G.op, u.Scales 1 ∧ u.IsEquiv ∧ P.qT.seq u = l.g.op := by
  intro P
  let : Abel (GSeq U R).op := (inferInstance : Abel P.Seq)
  exact compare _ (projection l).op (fun X => l.rank X)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime
