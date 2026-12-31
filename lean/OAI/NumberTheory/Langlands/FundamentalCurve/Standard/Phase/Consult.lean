module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Rig
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Flash
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Splice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
import OAI.NumberTheory.Langlands.TensorScalar

/-!
# Listening to one projector on a mounted frame
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith ED
open scoped Ac

variable {R S : Arith} {C : Ac} [Tensor C]
    {F : TFun C R.B} {G : TFun C S.B}
    (m : BasedMap F G)
variable [Division] {d : Type} [Fintype d] {A : Diagram d R.B}
  {Z : R.B} {t : Mor Z Z}

abbrev dub (m : AddMap R S) (A : Diagram d R.B) := A.post m.bundleAF

section

variable (m : TMap R S) {p : EndD (dub m.toAddMap A)} (h : Slides p)

include h in
lemma stitched_hark {k : Type} [Field k] (s : k →+* R.k) (t : Mor Z Z) :
    ∃ q, Hark (A := pad A Z) m.g q s (token A t) ∧
      ∀ W, Patch (knot m (A W) Z).hom (knot m (A W) Z).hom (epad p (m.bundle Z) W) (q W) := by
  let k W := knot m (A W) Z
  let q W := stroke (k W) (k W) (epad p (m.bundle Z) W)
  have e (W) : Patch (k W).hom (k W).hom (p W ▷ₐ _) (q W) := stitch ..
  have patch {W V} (f : ArrowOf A W V)
      (a : Patch (p W) (p V) (m.g.map f) (m.g.map f))
      (g : Mor (R.gen Z) (R.gen Z)) :
      Tells (A := pad A Z) m.g q (f ⊗ₐ g) := by
    exact ((a.tensor (Patch.refl _)).far (e W) (e V)
      (knot_patch m f g) (knot_patch m f g)).symm
  refine ⟨q,⟨?_, fun W => ?_, fun x => ?_⟩,e⟩
  · intro W V a
    change Tells (A := pad A Z) (W := W) (V := V) _ _ (R.gen.map (A.map a ▷ₐ Z))
    rw [gen_map_tMap]
    apply patch
    have e : m.g.map (R.gen.map (A.map a)) = _ := (m.bundle_map (A W) (A V) (A.map a)).symm
    erw [e]; exact h a
  · unfold token
    rw [gen_map_tMap]
    apply patch
    erw [AF.map_aid,AF.map_aid]
    exact Patch.id _
  · unfold Tells genericScalar
    erw [m.gT.map_tScalar]
    exact (tScalar_nat _ _).symm

end

namespace Palm
variable {k : Type} [Field k] [Algebra K0 k]
    {s : k →+* R.k} {X : C}
    (b : Palm s (token A t) (F.bundle X))

/-- Higher player. -/
def ascend : Gauge (pad (dub m.toAddMap A) (m.bundle Z)) (G.bundle X) :=
  ⟨fun W => rig m (A := A W) (Z := Z) (b.g.e W)⟩

lemma gain : ClearGain (b.ascend m) :=
  fun W => (rig_strict m (A := A W) (Z := Z) _ (b.strict W)).inv.rat

abbrev coeff (r) := m.arrow (KEnd.hom (b.ρ r))

lemma reads_ascend : (b.ascend m).Reads b.x (b.coeff m) := by
  intro W V a
  refine ((b.g.push m.toBasedAddMap).op_change (D := pad (dub m.toAddMap A) (m.bundle Z))
    (fun W => m.bundleT.mul (A W) Z) a ?_).trans
      ((b.g.op_push _ _).trans (congrArg _ (b.reads a)))
  have h := m.bundleT.mul_nat (A.map a) (aid Z)
  rw [AF.map_aid] at h; exact h

lemma align {p : EndD (dub m.toAddMap A)} (h : Slides p) :
    ∃ u, Tunes (b.ascend m) (epad p (m.bundle Z)) u ∧
      ∀ r, u ≫ₐ b.coeff m r = b.coeff m r ≫ₐ u := by
  obtain ⟨q,a,e⟩ := stitched_hark m.toTMap h s t
  obtain ⟨u,k,c⟩ := b.latch m.g q a
  have j := stitch (m.giso X) (m.giso X) u
  refine ⟨stroke (m.giso X) (m.giso X) u, fun W => ?_, fun r => ?_⟩
  · have n : Patch (m.g.iso (b.g.e W)).hom (m.g.iso (b.g.e W)).hom (q W) u :=
      Patch.rev (i := (m.g.iso (b.g.e W)).symm) (j := (m.g.iso (b.g.e W)).symm) (k W)
    have r : Patch ((b.ascend m).e W).hom ((b.ascend m).e W).hom _ _ := (e W).down (n.down j)
    exact r.rev
  · have n := stitch (m.giso X) (m.giso X) (m.g.map (KEnd.hom (b.ρ r)))
    exact Patch.far (c r) n n j j

end Palm
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
