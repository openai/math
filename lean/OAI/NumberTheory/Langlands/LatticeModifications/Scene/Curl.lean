module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Drift
import OAI.NumberTheory.Langlands.DG.Mist.Fog
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Twist

/-!
# Drifting through locally conjugate diagrams
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open _root_.CategoryTheory DG Filter

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode} [SealLaw]

theorem curl {f : A.seed.Map A.seed} (h : A.Ready)
    {I : Type} (l : Filter I) [l.NeBot] [CountableInterFilter l]
    (z : let X := A.gen m; let Y := X.pre f
         ∃ u : I → ∀ x, X.obj x ≅ Y.obj x, ∀ x y (e : A.seed.edge x y),
           ∀ᶠ i in l, X.map e ≫ (u i y).hom = (u i x).hom ≫ Y.map e) :
    Nonempty (A.Drift m f) := by
  let p : Mist := ⟨I,l,inferInstance,inferInstance⟩
  obtain ⟨u,a⟩ := z
  exact twist h (Seal.soft_ready p.soft (h.spec m).complete)
    p.meltStatic
    ⟨Graph.Rep.isoMk (fun x => p.fluff (fun i => u i x))
      (fun e => p.fluff_square _ _ _ _ (a _ _ e))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
