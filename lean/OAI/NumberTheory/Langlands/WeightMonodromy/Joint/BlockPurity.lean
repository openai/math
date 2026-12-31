module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Normalization
public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayTheorem
public import OAI.NumberTheory.Langlands.LocalWDAPI
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.Jordan.SemisimplePart

/-!
# Good-place block purity input
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

open WeilDegree LocalWeil

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {v : FinPlace F}


private theorem good_eq (hv : X.Good v) :
    X.ρ v.aFrob = (X.loc v).ρ (toGalois _ (frob _)) := by
  -- As in FRep.GlobalAPI.
  have hm : AbsGal.aFrob _ * (toGalois v.Comp (frob _))⁻¹ ∈ AbsGal.inertia _ := by
    rw [AbsGal.mem_inertia, map_mul, map_inv, mul_inv_eq_one,
        ← Multiplicative.toAdd.injective.eq_iff, degree_toGalois, ← deg_eq]
    simp
  have he := congrArg (· * (X.loc v).ρ (toGalois _ (frob _))) (hv.2 _ hm)
  rw [← map_mul, inv_mul_cancel_right, one_mul] at he
  exact he

private theorem iso_ss {k H : Type} [Field k] [Group H] {A B : FRep k H} (e : A.Iso B)
    (g : H) (h : Module.End.IsSemisimple (A.ρ g)) : Module.End.IsSemisimple (B.ρ g) := by
  obtain ⟨f⟩ := e
  exact Jordan.semisimple_of_surjective f.toLinearMap (f.isIntertwining _ _ _) f.surjective h

variable [PeriodRings] [LocalWDData] [LocalWDTheory] [AwayTheorem]

theorem good_ss (hg : X.Geometric) (hs : X.Simple) (hv : X.Good v) :
    Module.End.IsSemisimple (X.ρ v.aFrob) := by
  rw [good_eq hv]
  exact iso_ss (hg.wd_iso_of_good hv) (frob _) ((AwayTheorem.away hg hs).fss v hv.1)

theorem blockPurity [GoodPrimeTheorem] : BlockPurity where
  simple := by
    intro _ _ _ _ _ ι _ hg hs
    obtain ⟨w, hw⟩ := (GoodPrimeTheorem.simple hg hs).weight_int
    rw [hw, Int.floor_intCast]
    refine ⟨rfl, fun v hv => ⟨good_ss hg hs hv, fun z hz => ?_⟩⟩
    have hn := ((AwayTheorem.away hg hs).weight v hv z hz).map ι
    rw [hw, Rat.cast_intCast] at hn
    exact hn.norm

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
