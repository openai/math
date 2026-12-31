module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Rule
public import OAI.NumberTheory.Langlands.AG.Cancel
public import OAI.NumberTheory.Langlands.AG.ChowDegree
import OAI.NumberTheory.Langlands.AG.Op.CalibrationTest

/-! Collapsing a proper bivariant cycle to the base. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space

variable {k : Type} [Field k]

section
variable [BM (Space k)] [Biv (Space k)]
  {L X T U : Space k} {c : X ⟶ L} {u : T ⟶ L} {v : U ⟶ X} {d : U ⟶ T}

def sumOut (α : Op c) : A L :=
  α.post c (Category.comp_id _)

lemma sumOut_base (hc : BProper c) (s : IsPullback v d c u) (α : Op c) :
    sumOut (α.base s) = A.pull u (sumOut α) :=
  (α.post_base hc (.id _) (.id_vert _) s (Category.comp_id _) s).symm

lemma sumOut_post (hc : BProper c) (hv : BProper v)
    {g : U ⟶ L} (β : Op g) (e : v ≫ c = g) :
    sumOut (β.post v e) = sumOut β := by
  subst g
  exact β.post_post hv hc (.id _) rfl (Category.comp_id _) (Category.comp_id _)

lemma passed {m : U ⟶ L} {z : pt k ⟶ L} {φ : Op v}
    (h : Vent z c m φ) (α : Op c) :
    Vent.mass z c φ (α.thenAs φ h.over) = A.pull z (sumOut α) := by
  have p := pb.isPullback c z
  have q := pb.isPullback v (pb.fst c z)
  rw [← sumOut_base h.proper p]
  refine h.mass_eq p q ?_
  rw [Op.thenAs_base _ _ h.proper.rep h.rep p q (r := toPt _) rfl]
  rfl

lemma auxiliary (p : BProper T.toPt) (U : Space k) :
    BProper (prod.fst : U ×ₛ T ⟶ U) :=
  p.base (prod.isPullback U T).flip

lemma pinProper [ProperCancel (Space k)] (p : BProper T.toPt) (y : pt k ⟶ T) (U : Space k) :
    BProper (pin U y) :=
  .of_comp (BProper.id U) (auxiliary p U).rep

end

variable [ChowBM k] [Biv (Space k)] [Good (pt k)] [CycleAPI k]

lemma number_one : number (1 : A (pt k)) = 1 := by
  change ptDeg k ((Op.unit _).eval _) = _
  rw [Op.unit_eval, ptDeg_ptClass]

lemma number_spec [ChowPointAPI k] (z : A (pt k)) :
    number z • (1 : A (pt k)) = z := by
  obtain ⟨c,rfl⟩ := Op.pt_span z
  rw [map_smul, number_one, smul_eq_mul, mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
