module

public import OAI.NumberTheory.Langlands.PaletteImage

/-!
# Quadratic probe kernels

`ring:ker` (an intermediate step in P3 §23), added for completeness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Hyper CategoryTheory PTensor

variable {A R : Arena}

namespace Arena.SHom

variable (p : A.Hom R)

/-- Kernel of P on exterior grade two. -/
abbrev KerTwo := LinearMap.ker (p.L.comp (A.gr.piece 2).subtypeL).toLinearMap

/-- Would-be inclusion into Q. -/
def kernelPiece (i : ℤ) : p.KerTwo ⊗π[ℂ] A.gr.piece i →L[ℂ] A.Q :=
  map p.KerTwo.subtypeL (A.gr.piece i).subtypeL

lemma piece_homog (i x) : A.gradQ.Homog i (p.kernelPiece i x) := by
  induction x with
  | closed => exact (A.gradQ.isClosed _).preimage (p.kernelPiece i).continuous
  | tmul a b =>
    rw [kernelPiece, map_tmul]
    exact CGrade.Homog.twist b.prop _
  | add _ _ hx hy => rw [map_add]; exact hx.add hy

lemma piece_test (i) : p.test.comp (p.kernelPiece i) = 0 := by
  ext x y
  have hx : p x.val.val = 0 := x.prop
  simp [kernelPiece, hx]

lemma retract_piece (i) (T : Presentation p) :
    ∃ L : A.Q →L[ℂ] p.KerTwo ⊗π[ℂ] A.gr.piece i,
      L.comp (p.kernelPiece i) = ContinuousLinearMap.id _ _ ∧
      ∀ q, A.gradQ.Homog i q → p.test q = 0 → p.kernelPiece i (L q) = q := by
  let s := (A.gr.coord 2).comp T.sectionL
  let z := ContinuousLinearMap.id _ _ - s.comp (p.L.comp (A.gr.piece 2).subtypeL)
  let r : A.gr.piece 2 →L[ℂ] p.KerTwo := z.codRestrict _ fun x => by
    change p (x.val - A.gr.proj 2 (T.sectionL (p x.val))) = 0
    rw [map_sub, ← p.proj, T.split, (p.homog x.prop).proj_self, sub_self]
  let L := map r (A.gr.coord i)
  refine ⟨L, ?_, fun q hq t => ?_⟩
  · ext x y
    have rx : r x.val = x := by
      refine Subtype.ext ?_
      change x.val - s (p x.val.val) = x.val
      rw [show p x.val.val = 0 from x.prop, map_zero, sub_zero]
    have cy : A.gr.coord i y.val = y :=
      Subtype.ext (CGrade.Homog.proj_self y.prop)
    simp [kernelPiece, L, rx, cy]
  · have he : (p.kernelPiece i).comp L =
        A.gradQ.proj i - (map s (A.gr.proj i)).comp p.test := by
      rw [CGrade.proj_twist]
      ext x y
      simp [kernelPiece, L, r, z, map_sub]
    change (p.kernelPiece i).comp L q = _
    rw [he]
    simp [t, hq.proj_self]

end Arena.SHom

namespace Palette.Input

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module ℂ L]
  {P : Palette A L} {T : Trial ℂ C L} {W : Submodule ℂ L} {p : A.Hom R}
  (h : P.Input T J W p)
include h

/-- Inclusion with bounded retraction, onto the joint kernel of probe weights
in that multiplier grade. -/
theorem kernel_piece (i) :
    (∃ f : A.Q →L[ℂ] p.KerTwo ⊗π[ℂ] A.gr.piece i,
      Function.LeftInverse f (p.kernelPiece i)) ∧
    ∀ q, q ∈ Set.range (p.kernelPiece i) ↔ A.gradQ.Homog i q ∧ q ∈ P.family.ker W := by
  obtain ⟨f, hf, hg⟩ := p.retract_piece i h.presents.some
  refine ⟨⟨f, fun x => DFunLike.congr_fun hf x⟩, fun q => ?_⟩
  rw [h.ker_iff]
  refine ⟨?_, fun ⟨e,t⟩ => ⟨f q, hg q e t⟩⟩
  rintro ⟨x,rfl⟩
  exact ⟨p.piece_homog i x, DFunLike.congr_fun (p.piece_test i) x⟩

end Palette.Input
end OAI.NumberTheory.Langlands
