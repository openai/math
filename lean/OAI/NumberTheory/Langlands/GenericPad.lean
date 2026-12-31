module

public import OAI.NumberTheory.Langlands.ArithGeneric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentDefs
public import OAI.NumberTheory.Langlands.PadDefs
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.AF.AFIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-! # Descent of Gaussian-register points through neutral spectators -/

public section

namespace OAI.NumberTheory.Langlands

theorem RankHom.exists_score {L M : Type*}
    [CompleteLattice L] [Ranked L] [CutOK L] [CompleteLattice M] [Ranked M] [CutOK M]
    (f : RankHom L M) (hf : 0 < f.scale) (x : Score2 M)
    (h : ∀ t, ∃ v, f v = x.ge t) :
    ∃ y : Score2 L, f.mapScore y = x.toScore := by
  choose v hv using h
  have hi := f.injective hf
  let y : Score L := ⟨v,
    fun t => hi (by simpa [f.map_iInf,hv] using x.ge_eq t),
    hi (by simp [f.map_iSup,hv]),
    hi (by simp [f.map_iInf,hv])⟩
  have e : f.mapScore y = x.toScore := Score.ext (funext hv)
  exact ⟨⟨y,(f.l2_mapScore_iff hf y).mp (e.symm ▸ x.l2)⟩,e⟩

namespace ArithmeticIntersections.Arith

open scoped Ac
variable {R : Arith} (A B : Row R.B)

theorem padFlip_gen :
    (Row.Iso.padFlip A B).bdlGen =
      spectatorSwap A.bdl.gen B.bdl.gen B.bdl.gen := by
  have l : R.gen.iso (tAssoc A.obj B.obj B.obj) = tAssoc A.bdl.gen B.bdl.gen B.bdl.gen :=
    IsoA.ext (Bundle.map_tAssoc_hom A.bdl B.bdl B.bdl)
  have m : R.gen.iso ((IsoA.refl A.obj).tensor (tBraid B.obj B.obj)) =
      (IsoA.refl A.bdl.gen).tensor (tBraid B.bdl.gen B.bdl.gen) := by
    apply IsoA.ext
    refine (Bundle.map_tensor A.bdl (B.bdl.tensor B.bdl) A.bdl (B.bdl.tensor B.bdl)
      (aid A.bdl.obj) (tBraid B.bdl.obj B.bdl.obj).hom).trans ?_
    rw [Bundle.map_aid,Bundle.map_tBraid_hom]
    rfl
  change R.gen.iso (spectatorSwap A.obj B.obj B.obj) = _
  rw [spectatorSwap, AF.iso_trans, AF.iso_trans, m, AF.iso_symm, l]; rfl

variable [LengthComplete R.G]

private theorem score_pad (x : R.generic A) :
    ((A * B).toScore (R.generic.mul x 0)).toScore =
      (A.toScore x).toScore.cyl B.bdl.gen := by
  rw [Row.toScore_mul, Row.toScore_zero]
  exact (Sb.pair A.bdl.gen B.bdl.gen).tensor_zero _

theorem generic_pad (h : R.DescendsCuts) (hb : B.bdl.Neutral) :
    R.generic.Pad A B := by
  intro x hx
  have hs := congrArg (fun y => ((A * B * B).toScore y).toScore) hx
  rw [Row.toScore_act,padFlip_gen,score_pad] at hs
  have ex t : ReplicaCut (P := A.bdl.gen) (H := B.bdl.gen) (((A * B).toScore x).ge t) :=
    congrArg (fun y => Score.ge y t) hs
  let f := (Sb.pair A.bdl.gen B.bdl.gen).leftHom
  have hf : 0 < f.scale := by
    rw [show f.scale = rk (⊤ : Sb B.bdl.gen) from rfl,Sb.rk_top]
    exact B.dim_pos
  obtain ⟨y,hy⟩ := f.exists_score hf ((A * B).toScore x)
    (fun t => h _ B.bdl hb B.dim_pos _ (ex t))
  refine ⟨A.ofScore y,(A * B).toScore.injective ?_⟩
  refine Score2.ext ?_
  rw [score_pad, Row.toScore_ofScore]
  exact congrArg Score.ge hy.symm

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
