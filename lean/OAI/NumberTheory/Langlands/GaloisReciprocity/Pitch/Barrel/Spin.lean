module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Barrel

/-!
Symmetries allowed by envelope.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Gr ArithmeticIntersections

variable {R : Arith} [R.Coherent] {E : Base} [E.Valid]
  {I : Type} {U : UFrame I} {g : I → Geo} {κ : ∀ i, Skyview (g i)}
  {r : Recipe U g κ} {s : Frame U}
  {w : ℝ} {X : Crumb} {W : Window}

namespace Barrel

variable (b : Barrel R E s r)


lemma spin {f : r.Gate} (hf : r.Fixed f) (hw : 0 < w) :
    ∃ a c, b.sponge.Turn f w a c := by
  let e (i) : IsoA ((b.V i).T w).obj ((b.V i).T w).obj :=
    (b.h i).turn w (Mill.tw _ (f i))
  have inv : ∀ᶠ i in U.f, ∀ t,
      (((b.V i).T w).map ((b.V i).T w) (e i).hom).push ((b.sponge.E.y w i).ge t) =
        (b.sponge.E.y w i).ge t := by
    filter_upwards [b.puffy hw,hf] with i ⟨hi,h,p⟩ hf'
    intro t
    rw [show b.sponge.E = b.env from rfl,p]
    exact (b.h i).puff_invariant h hi t hf'
  refine ⟨fun i => (e i).hom, fun i => (e i).inv,
    ⟨hw.le, hw.le, inv.mono fun i hi t => (hi t).le⟩, ⟨hw.le, hw.le, ?_⟩,
    Eventually.of_forall (fun i => ⟨(e i).hom_inv, (e i).inv_hom⟩), ?_, ?_⟩
  · filter_upwards [inv] with i hi
    intro t
    conv_lhs => rw [← hi t]
    rw [← Mor.seq_push, ← Arith.Bundle.map_seq, IsoA.hom_inv, Arith.Bundle.map_aid]
    simp
  · intro X _
    exact Eventually.of_forall fun i x => (b.h i).turn_dry (X := grow X) _ x
  · intro X W hx hp
    exact hp.mono fun i hi x => (b.h i).turn_wet (X := grow X) hx hi _ x

end Barrel
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
