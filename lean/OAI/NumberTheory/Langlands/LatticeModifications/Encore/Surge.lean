module

public import OAI.NumberTheory.Langlands.StageRightFocus
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Tremolo
import OAI.NumberTheory.Langlands.PerformanceRuffle

/-! # Sparse variant of Encore.swell -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Encore
open DG _root_.CategoryTheory Filter
open scoped Ac

variable {ι : Type} {L : Lab ι} {S : Scene L} {m : Seal.Mode}
  [SealLaw] {A : Ac.{0}} [Tensor A]
  (p : Mist)
variable {J : Graph} {j : J.Map S.seed}
local notation "g" => Graph.Rep.pre (S.gen m) j

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
set_option backward.isDefEq.lazyProjDelta false

/-- As `swell`, on a resolving graph. -/
theorem surge (s : S.Acoustic m) (r : (S.gen m).Resolves j)
    (e : Performance (S.sec m).C A)
    (inner : ∀ a, S.Inner m (e.actor a)) (a b : A)
    (u : p.I → ∀ x, IsoA (e.action ((g).seat x) a) (e.action ((g).seat x) b))
    (nat : ∀ {x y} (f : J.edge x y), ∀ᶠ i in p.l,
      e.action.map ((g).speak f) (aid a) ≫ₐ (u i y).hom =
        (u i x).hom ≫ₐ e.action.map ((g).speak f) (aid b)) :
    ∃ v, Tremolo e a b p.l v ∧
      ∀ x, ∀ᶠ i in p.l, (v i ((g).seat x)).hom = (u i x).hom := by
  simp only [Performance.action,Orch.action_aid] at nat
  let F z := (e.perform.obj z).seq (p.fogOver _)
  have eq z : (F z).enh = (p.melt _).comp (e.actor z) :=
    OverAF.seq_enh (e.perform.obj z) (p.fogOver _)
  have hz z : S.Haze p m (F z).enh := ⟨_,inner z,eq z⟩
  obtain ⟨t,⟨r,hr⟩,ht⟩ := ((s.through p).sparse r).lift_iso (hz a) (hz b)
    (fun x => p.mixIso (fun i => u i x)) (fun f => p.mixIso_square (nat f))
  choose v h using fun x => p.surf_iso (t.app x)
  refine ⟨fun i x => v x i, ⟨?_,?_⟩, fun x => p.of_mix ((h _).trans (ht x))⟩
  · intro x y f
    simp only [Performance.action,Orch.action_aid]
    change ∀ᶠ i in p.l, (e.data.obj a).map f ≫ₐ (v y i).hom =
      (v x i).hom ≫ₐ (e.data.obj b).map f
    apply p.of_mix
    rw [← Mist.mix_comp, ← Mist.mix_comp,h,h,← Mist.mix_const,← Mist.mix_const]
    exact t.natural f
  · intro K l x
    refine p.shards (F := e.actor a) (G := e.actor b)
      (fun i x => (v x i).untri) (Aligned.adjust r (eq a) (eq b)) ?_ l x
    intro y
    exact ((Aligned.adj r (eq a) (eq b)).vertex y).eq.trans
      ((congrArg (·.app y) hr).trans (h y).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Encore
