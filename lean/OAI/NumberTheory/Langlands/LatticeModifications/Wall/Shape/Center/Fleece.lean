module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Radium
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Comet
import OAI.NumberTheory.Langlands.AG.ChowDegree
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.NPoly

/-!
# The standard tile computation for bare creation

The standard self-normal density computes the same scalar as
weft self-pairing. And for trace readout on each label, the answer
can always be rendered by a homogeneous tint polynomial with
the desired preferred form in the bare center's top degree.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space MvPolynomial

variable {R : Roster} {S : Shape R} {c : S.Center}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [CycleAPI R.k]

omit [Orientation R.k] in
lemma ptDeg_scalar (r : ℚ) :
    ptDeg R.k ((r • 1 : A (pt R.k)).eval (ptClass R.k)) = r := by
  rw [← A.cap_id,map_smul,map_one]
  simp [ptDeg_ptClass]

variable
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [TileOrientationLaws R.p R.k R.n R.E]

section
variable [Grass.API] [Mosaic.LoomFrillLaw R.p R.k R.n R.E]

omit [Good (pt R.k)] [CycleAPI R.k] [TileOrientationLaws R.p R.k R.n R.E] in
lemma Seamless.shade (hc : c.Seamless)
    {X : Space R.k} {f : X ⟶ c.a.tile R.p R.k} {z : pt R.k ⟶ latSpace R.p R.k R.n R.E}
    (sq : IsPullback f (toPt _) (c.a.tileBase R.p R.k) z) :
    A.pull f ((c.a.weft R.p R.k).base (c.a.tileChain_self ..)) =
      c.a.dye R.p R.k f (c.a.normal MvPolynomial.X 0) := by
  rw [hc.fixed f (Mosaic.LoomFrillLaw.fixed_lit c.a f sq.w),Mosaic.dye,
    ← AlgHom.coe_toRingHom,c.a.map_normal]
  simp [Function.comp_def]

lemma Seamless.standard [WeftSelfPair R.p R.k R.n R.E]
    (hc : c.Seamless) :
    c.readTint (c.a.normal X 0) = c.a.selfScalar := by
  unfold readTint Mosaic.mossOrient
  rw [← hc.shade (c.a.moss_pb ..), ← Op.pull_integral _ (c.a.tileBase_proper ..),
    c.a.weft_self_pair R.p R.k,map_smul,map_one]
  exact ptDeg_scalar _

end

variable [Mosaic.MossLaw R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]

lemma Witness.stitch {a : ℕ} {ζ : Postmark R.p R.k R.n R.σ a}
    {x : S.Scroll c.i a} {p} (hp : c.Witness ζ x p) (g) :
    c.readTint (p * g) = ζ.weight (bounded.act (Corr.transpose (c.a.imprint R.p R.k g)) x) := by
  have s : IsPullback (pb.fst ..) (toPt _) (c.a.tileBase R.p R.k) ζ.anchor := pb.isPullback ..
  have v := hp.integral (c.a.dye R.p R.k (𝟙 _) g)
  rw [← map_mul,Op.pull_integral _ (c.a.tileBase_proper ..) s,c.a.pull_dye R.p R.k,Category.comp_id,
    Mosaic.MossLaw.integral_eq c.a s] at v
  unfold readTint
  rw [v]
  exact ptDeg_scalar _

omit [CycleAPI R.k] [TileOrientationLaws R.p R.k R.n R.E] in
lemma Seamless.witness [Grass.API] [Mosaic.LoomFrillLaw R.p R.k R.n R.E]
    [Mosaic.DecorateLaw R.p R.k R.n R.E]
    (hc : c.Seamless) {a : ℕ} (ζ : Postmark R.p R.k R.n R.σ a)
    {x : S.Scroll c.i a} {i : ℕ} (hx : x.HasDegree ((i : ℤ) - wordDim c.profile.word)) :
    ∃ p, c.Witness ζ x p ∧ p.IsHomogeneous i ∧
      (i = c.a.dim → p = c.a.tear ζ x • c.a.normal X 0) := by
  have s : IsPullback (pb.fst ..) (toPt _) (c.a.tileBase R.p R.k) ζ.anchor := pb.isPullback ..
  obtain ⟨ψ,hψ,e,w⟩ := Mosaic.DecorateLaw.answer c.a ζ i x hx
  by_cases h : i = c.a.dim
  · subst i
    refine ⟨_,w _ ?_,?_,fun _ => rfl⟩
    · rw [e rfl,map_smul,map_smul,map_smul,c.a.pull_dye R.p R.k,Category.comp_id,hc.shade s]
    · apply Submodule.smul_mem (homogeneousSubmodule _ _ _)
      exact c.a.homogeneous_normal X (isHomogeneous_X _) _ (isHomogeneous_zero ..)
  obtain ⟨p,hp,ep⟩ := Mosaic.MossLaw.represent c.a s hψ
  refine ⟨p,w _ ?_,hp,fun e => (h e).elim⟩
  rw [c.a.pull_dye R.p R.k,Category.comp_id,ep]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
