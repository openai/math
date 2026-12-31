module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchDesc
import OAI.NumberTheory.Langlands.AG.ZarSurj.ZarRed
import OAI.NumberTheory.Langlands.AG.EO.Descent
import OAI.NumberTheory.Langlands.AG.GD.Transform.EQCTransform

/-! # Checking matching locally -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] [WK.StackAPI k] {Y : Node k} {U : Space k}
  {f : U ⟶ Y.space} {ι : Type} [Finite ι]
  {H : (ι → ℝ) →ₗ[ℝ] EPicR Y.gd} {j : ℕ}

lemma MatchOn.of_restrict (hf : ZarSurj f) {t x A}
    (h : MatchOn (Y.restrict f) ((EPicR.pull (Y.fromRestrict f).map).comp H)
      j (ptMap f ⁻¹' t) ((Y.fromRestrict f).kPull x) A) :
    MatchOn Y H j t x A := by
  intro Z u r e
  let p := ((pb u.f f).red Set.univ).ι
  let v := Z.fromRestrict (p ≫ pb.fst _ _)
  let g := p ≫ pb.snd _ _
  have q : g ≫ f = (v.trans u).f := by
    change (_ ≫ _) ≫ f = (_ ≫ _) ≫ _
    rw [Category.assoc,←pb.condition,← Category.assoc]
  let w : Map (Z.restrict (p ≫ pb.fst _ _)) (Y.restrict f) :=
    ⟨g,(v.trans u).map.lift g q,fun _ a => (v.trans u).sub (by
      rw [Set.mem_preimage,← q,ptMap_comp]; exact a)⟩
  have a : (w.trans (Y.fromRestrict f)).Agrees (v.trans u) := ⟨.ofEq q rfl⟩
  apply Match.of_restrict ((EO.zarFst u.f hf).red_cover r)
  have b := h w (reduced_red _) (fun y => by
    change ptMap f (ptMap g y) ∈ t
    rw [← ptMap_comp,q]
    simp only [Map.trans,ptMap_comp]; exact e _)
  rw [← Map.kPull_trans,a.kPull_eq,Map.kPull_trans] at b
  convert b using 1
  apply LinearMap.ext
  intro z
  change EPicR.pull v.map (EPicR.pull u.map _) = EPicR.pull w.map (EPicR.pull _ _)
  rw [← EPicR.pull_comp,← EPicR.pull_comp]
  exact DFunLike.congr_fun a.some.epicR.symm _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
