module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill.Bridge
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Wsp
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tangent
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Shift
import OAI.NumberTheory.Langlands.Sb.SbPair
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Wandering invoice via splitting on disjoint supports
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Level
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

namespace Mill

/-- Restrict a wandering point of L to any lower level. -/
@[expose] public def Projects (L : T.Level) : Prop :=
  ∀ (M : T.Level), M ≤ L →
  ∀ (x : L.Pt), L.arena.Wandering x →
  ∃ y : M.Pt, (¬ IsCompact (MulAction.orbit M.Z y)) ∧
    ∀ (X : B.R.N) (p : B.R.wires.pred X), M.D.sub.mem p → L.D.wsp x p = M.D.wsp y p

variable [B.Valid] [T.Valid] [LevelSourceAPI] {L : T.Level}
  {q : LieQuotient T.K} {m : Mill q} {A C : Profile q.G}

private theorem mem (le : lie q ≤ L) (m : Mill q) (A : Profile q.G) :
    L.D.sub.mem (X := m.wire) (m.kernel A) :=
  (L.mem_iff_core _).mpr (m.core_act le A).1

variable [HaveLevelContact]

set_option backward.isDefEq.respectTransparency.types false in
private theorem split (law : (lie q).D.WspLaws)
    (hw : A.mass + C.mass ≤ m.w)
    (hd : Disjoint (Function.support A) (Function.support C))
    (y : (lie q).Pt) (hy : ¬ IsCompact (MulAction.orbit (lie q).Z y)) :
    (lie q).D.wsp y (X := m.wire) (m.kernel A) ⊔ (lie q).D.wsp y (m.kernel C) = ⊤ := by
  have inj : Function.Injective (fun z : (lie q).Z => z • y) :=
    fun a b e => inv_mul_eq_one.mp (wandering hy (a⁻¹ * b) (by
      change a • y = b • y at e
      rw [mul_smul, ← e, inv_smul_smul]))
  have bare := m.works.contactLaws.split y hw (by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, eq⟩
    exact Set.disjoint_left.mp hd ha ((inj eq) ▸ hb))
  rw [tanKernel_eq_wsp _ _ _ _ _ m.neutral,
      tanKernel_eq_wsp _ _ _ _ _ m.neutral] at bare
  unfold kernel
  rw [Sb.tensor_top, Sb.tensor_top]
  erw [law.wsp_right y m.V (m.works.mem_kernel m.hw A),
       law.wsp_right y m.V (m.works.mem_kernel m.hw C)]
  change (Sb.pair ..).left _ ⊔ (Sb.pair ..).left _ = ⊤
  erw [← map_sup, bare, map_top]

set_option backward.isDefEq.respectTransparency.types false in
public theorem wanderingInvoice [L.CoreScores] (laws : ∀ M : T.Level, M.D.WspLaws)
    (proj : Projects L) : WanderingInvoice L := by
  intro q m A C X Y i p h hw hd x hx
  obtain ⟨y, hy, e⟩ := proj _ h.below x hx
  refine q_seq_of_wsp_sup (laws L) h.into.firm h.onto.firm (mem h.below _ _)
    (mem h.below _ _) h.into.image h.onto.ker x ?_
  rw [e _ _ (mem le_rfl _ _), e _ _ (mem le_rfl _ _), sup_comm]
  exact split (laws _) hw hd y hy

end Mill
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
