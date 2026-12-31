module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.Far
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Yoke
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus

/-!
# The fold seen through the diagonal layer

The Far wire lives in a fine product, fixed by diagonal action of R.H.
Fold with relative offset centralizing R.H: we land in R.unary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock

open WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L R : T.Lock)
  {X : B.R.N}

open LatticeModifications.Slot

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [T.ProductLaws]

omit [HaveDiagLength] in
lemma farYoke : Yoke none (some ()) := ⟨by decide, by decide⟩

/-- Offset preserving the diagonal symmetry. Includes pure times. -/
def NeutralOffset (z : T.Z) := ∀ k ∈ R.H, (1, k) * z = z * (1, k)

lemma exists_farFold (z : T.Z) (hz : R.NeutralOffset z) :
    ∃ f : (L.FarWire R).Spec R.unary, ∀ {X} (x : (L.FarWire R).pred X),
      R.unarySub.incl (f.sp x) =
        L.unarySub.incl ((farYoke.fold L z).sp (L.farEmb R x)) := by
  apply (L.unarySub.incl.spec.comp ((farYoke.fold L z).comp
    (L.farEmb R).spec)).exists_lift
  refine fun x => ⟨⟨_, R.mem_unarySub.mpr fun k hk => ?_⟩, rfl⟩
  simp only [Spec.comp_sp, Emb.spec_sp, ← incl_shift]
  have h := farYoke.fold_act L (fun _ => (1, k)) z (L.farEmb R x)
  rw [L.far_fixed R x hk, mul_assoc, ← hz k hk, inv_mul_cancel_left] at h
  rw [← h]

def farFold (z : T.Z) (hz : R.NeutralOffset z) := (L.exists_farFold R z hz).choose

lemma incl_farFold (z : T.Z) (hz : R.NeutralOffset z) (x : (L.FarWire R).pred X) :
    R.unarySub.incl ((L.farFold R z hz).sp x) =
      L.unarySub.incl ((farYoke.fold L z).sp (L.farEmb R x)) :=
  (L.exists_farFold R z hz).choose_spec x

lemma near_farFold (hle : L.H ≤ R.H) (z : T.Z) (hz : R.NeutralOffset z)
    (x : (L.FarWire R).pred X) :
    L.nearEmb R hle ((L.farFold R z hz).sp x) =
      (farYoke.fold L z).sp (L.farEmb R x) :=
  L.unarySub.incl.injective (L.incl_farFold R z hz x)

/-- Fold at relative offset 1 on the diagonal layer. -/
abbrev farTie := L.farFold R 1 (by intro k _; rw [mul_one, one_mul])

lemma incl_farTie (x : (L.FarWire R).pred X) :
    R.unarySub.incl ((L.farTie R).sp x) =
      L.unarySub.incl ((farYoke.fold L 1).sp (L.farEmb R x)) :=
  L.incl_farFold R _ _ x

lemma near_farTie (hle : L.H ≤ R.H) (x : (L.FarWire R).pred X) :
    L.nearEmb R hle ((L.farTie R).sp x) =
      (farYoke.fold L 1).sp (L.farEmb R x) :=
  L.near_farFold R hle _ _ x

lemma farTie_axis (hle : L.H ≤ R.H) (j : Option Unit) (x : R.unary.pred X) :
    (L.farTie R).sp (L.farAxis R hle j x) = x := by
  apply (L.nearEmb R hle).injective
  rw [near_farTie, farEmb_farAxis]
  cases j with
  | none => exact farYoke.fold_i ..
  | some u => exact (farYoke.fold_y ..).trans (L.unaryAct.act_one_app _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
