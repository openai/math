module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Drift
import OAI.NumberTheory.Langlands.DG.AtV
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Twist the section category

Small variation of `Scene.Ready.lift`. Instead of a priced complete target
receiving the two arrows, use a detector reflecting isotypes and satisfying
the specific `Seal.Ready` obligations for lifting across itself.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory.Langlands

open _root_.CategoryTheory DG

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
variable {D : DGCat.{0}} [Stable D] {δ : Enh (A.sec m).C D} [SealLaw]
variable {f : A.seed.Map A.seed}

theorem twist (h : A.Ready) (r : (A.seal m).Ready m δ δ)
    (t : ∀ F, (δ.h ≅ F ⋙ δ.h) → StaticAll F)
    (z : Nonempty ((A.gen m).post δ.h ≅ ((A.gen m).pre f).post δ.h)) :
    Nonempty (A.Drift m f) := by
  let g := (A.gen m).pre f
  let X : Diag A.seed.shape (A.sec m).C := (A.seal m).gen
  have agree : Nonempty (δ.comp g.diag ≅ δ.comp X) := by
    rw [sketch_iso,δ.sketch_comp,g.sketch_diag,δ.sketch_comp]
    exact ⟨z.some.symm⟩
  obtain ⟨G,e,i⟩ := (h.spec m).lift r agree
  let giso : δ.h ≅ G.h ⋙ δ.h := (isoH e.some).symm ≪≫ eqToIso (δ.comp_h G)
  have still := (t _ giso).iso (DMap.hMk G).symm
  refine ⟨⟨DMap.mk G, ⟨?_,?_⟩, still⟩⟩
  · have j := (sketch_iso (X := G.comp X) (Y := g.diag)).mp i
    rw [G.sketch_comp,g.sketch_diag] at j
    exact ⟨(A.gen m).postIso (DMap.hMk G) ≪≫ j.some⟩
  · intro p _
    let P := (A.sec m).P.price p
    refine ⟨one_pos, fun Y => ?_, fun _ Y hy => ?_, fun _ Y hy => ?_⟩
    · rw [Complex.ofReal_one, one_mul]; exact P.Z_iso (still.obj Y).some.symm
    · exact P.high_iso hy (still.obj Y).some
    · exact P.low_iso hy (still.obj Y).some

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
