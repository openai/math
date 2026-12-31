module
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.Renderer
import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-! # Rendering the step equations -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.Renderer.Genuine

open scoped Ac

variable {I : Type} {U : UFrame I} {B : I → Bench}
  {A C : Ac.{0}} [Tensor A] {F : AF A C}
  {R : Renderer U B F} {D : Active F}
  (h : R.Genuine D)
  {x y z w a b : thread U B}
include h

lemma lastStep {e : IsoA (x ⊗ₒ tUnit _) y} {g : Arr y x}
    (s : ∀ᶠ i in U.f, wire e.hom i ≫ₐ g i = wire (tRUnit x).hom i) :
    F.map (R.via x ◁ₐ R.via.unit.hom) ≫ₐ F.map (R.pass _ e).hom ≫ₐ R.showArr g =
      F.map (tRUnit _).hom := by
  have s' : R.showArr (thenDo (wire e.hom) g) = R.showArr (wire (tRUnit x).hom) := h.same s
  rw [h.pass_hom,Mor.seq_assoc,← h.seq,s',h.passive]
  unfold clasp
  rw [← F.map_seq, ← F.map_seq,R.via.runit]

lemma joinStep {e : IsoA (x ⊗ₒ a) y} {f : IsoA (y ⊗ₒ b) z}
    {g : Arr z w} {d : IsoA (x ⊗ₒ a ⊗ₒ b) w}
    (s : ∀ᶠ i in U.f,
      wire (e.hom ▷ₐ b) i ≫ₐ wire f.hom i ≫ₐ g i =
        wire (tAssoc ..).hom i ≫ₐ wire d.hom i) :
    F.map ((R.pass _ e).hom ▷ₐ R.via b) ≫ₐ F.map (R.pass _ f).hom ≫ₐ R.showArr g =
      F.map (tAssoc ..).hom ≫ₐ F.map (_ ◁ₐ (R.via.mul a b).hom) ≫ₐ
      F.map (R.pass _ d).hom := by
  dsimp only [pass,IsoA.trans_hom,AF.iso]
  rw [wr_seq,← raₐ% F.map_seq,Mor.seq_assoc,raₐ% R.via.mul_nat_right]
  simp only [F.map_seq,Mor.seq_assoc]
  have s' : R.showArr (thenDo (wire (e.hom ▷ₐ b)) (thenDo (wire f.hom) g)) =
      R.showArr (thenDo (wire (tAssoc ..).hom) (wire d.hom)) := h.same s
  rw [← h.passive, ← h.passive, ← h.seq, ← h.seq, s',h.seq,h.passive,h.passive]
  simp only [← F.map_seq]
  rw [raₐ% R.via.assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.Renderer.Genuine
