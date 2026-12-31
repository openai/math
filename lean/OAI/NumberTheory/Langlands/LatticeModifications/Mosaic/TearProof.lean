module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Manifest
import OAI.NumberTheory.Langlands.AG.Op.Rescale
import OAI.NumberTheory.Langlands.AG.StrongIso

/-! Decoration and tear laws. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open AG Space uBranch Railway

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {a t l : ℕ} {w : List (Step n E)}
  (c : Mosaic w)

variable (p k n E) [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
  [TileOrientation p k n E] [TileOrientationLaws p k n E]
  [ChainOrientation p k n E] [MarkerOrientation p k n E] [JetOrientation p k n E]

theorem tearLaw [DecorateLaw p k n E] : TearLaw p k n E where
  pd_stitch {σ w} c {a t l} r z := by
    erw [stitch, ← decorate_one, DecorateLaw.stitch c r, map_one, A.one_def,
      Op.thenAs_unit _ ((c.tileChain_proper ..).base (c.eye_pb ..)).rep]
  pd_tear {σ w} c {a t l} r z x h := by
    obtain ⟨_,_,e,g⟩ := DecorateLaw.answer c z c.dim x
      (by rw [c.wordDim_eq]; convert h using 1; omega)
    have h0 : A.pull (c.iris p k σ l) ((c.weft p k).base (c.tileChain_self p k)) =
        c.halo p k σ l := by
      unfold halo blink
      erw [A.pull_apply, Op.base_base, Op.base_base]
      exact Op.base_congr _ (by simp)
        ((Category.comp_id _).trans (c.eye_pb ..).w)
    erw [(g _ (e rfl).symm).pd r, map_smul, h0, Op.smul_thenAs]


variable [ChainOrientationLaws p k n E] [MarkerOrientationLaws p k n E] [JetOrientationLaws p k n E]
  [CycleAPI k] [ChowModelAPI k] [ChowPointAPI k] [FlatBasic k] [AffineEtaleAPI k]
  [MarkProper p k n E] [PairProper p k n E]
  [JetHomotopy p k n E] [JetAcyclic p k n E] [LoftLaw p k n E]
  [MarkerAPI p k n E] [PostmarkAPI p k n E] [Pristine p k n E] [PristinePD p k n E]
  [WeftSelfPair p k n E]

theorem decorateLaw (top : ∀ {σ : E ≃ E} {w : List (Step n E)} {a : ℕ}
    (c : Mosaic w) (z : Postmark p k n σ a)
    (u : A (c.loomPatch z)), u.HasDegree c.dim → (c.flagPost z).integral u = 0 → u = 0) :
    DecorateLaw p k n E where
  stitch {σ w} c {a t l} r z u := c.sewn r z u
  answer {σ w} c {a} z q x hx := by
    have h := c.manifest_degree z x hx
    refine ⟨_,h,?_,fun u e => ⟨fun v => ?_,?_⟩⟩
    · rintro rfl
      apply sub_eq_zero.mp
      refine top c z _ ?_ ?_
      · rw [← Op.mem_graded]
        apply Submodule.sub_mem _ h
        apply Op.HasDegree.pull
        exact Submodule.smul_mem (Op.graded _ _) _ ((c.weft_degree ..).base _)
      · have g := c.integral_reply z x 1
        erw [map_one,mul_one,decorate_one] at g
        rw [map_sub,g]
        unfold flagPost tear
        erw [← Op.pull_integral _ (c.tileBase_proper ..) (pb.isPullback ..),
             map_smul, c.weft_self_pair p k, smul_smul, div_mul_cancel₀ _ c.selfScalar_ne, map_smul,
             map_one, sub_self]
    · erw [Op.pull_integral _ (c.tileBase_proper ..) (pb.isPullback ..), map_mul, e]
      exact c.integral_reply z x v
    · intro t l r
      exact c.displayed r z x u (c.tag_match z x r u e)

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
